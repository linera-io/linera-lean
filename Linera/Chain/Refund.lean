import Linera.Chain.Certified

/-!
# Closed chains and refunds

What happens to a tracked (asset-bearing) bundle whose recipient closes
before consuming it. The implementation (`linera-protocol`, read
2026-12-24):

* a closed chain refuses to **accept** any incoming message
  (`linera-chain/src/block_tracker.rs`, `MessageAction::Accept`:
  `ensure!(!closed, ClosedChain)`), and a block of a closed chain may
  contain only rejected incoming bundles
  (`linera-chain/src/chain.rs`, `has_only_rejected_messages`);
* a closed chain may **reject** every message, protected ones included
  (`block_tracker.rs`, `CannotRejectMessage` unless closed);
* rejecting a **tracked** message sends a `Bouncing` copy of it, with its
  grant, back to the sender (`bounce_message`,
  `linera-execution/src/execution_state_actor.rs`);
* the client proposes, on a closed chain, a block rejecting every pending
  bundle (`linera-core/src/chain_worker/state.rs`, auto-reject of
  `requested_pending_message_bundles`).

The first and third points are stated here as properties of the certified
ledger (`Ledger.RespectsClosure`, `Ledger.Bounces`): each is a check or a
deterministic effect of block execution at every honest validator, in the
same way `Ledger.Accepted` records the cross-chain check. We prove:

* `Ledger.closed_consumed_rejected`, `Ledger.closed_consumed_bounces`:
  a bundle consumed by a closed chain is rejected, and every tracked
  message in it bounces back to its sender in the same certified block;
* `Ledger.action_unique`, `Ledger.fate_unique`: a bundle is consumed at
  one height, with one action (with `Ledger.exactly_once`);
* `Inbox.run_noSkip`, `Node.Reach.tracked_not_skipped`: a validator
  never consumes past a delivered non-skippable (tracked, protected, or
  granted) bundle without consuming it: such a bundle can be neither lost
  nor silently dropped;
* `Node.Reach.autoReject_accepts`: on a closed chain, the block rejecting
  every pending bundle of a sender always passes the cross-chain check, so
  a refund can always be proposed;
* `Ledger.refund_of_autoReject`: if such a block is certified, every
  tracked message pending at the proposer's view bounces back.

Not modelled: who may propose on a closed chain (its owners are unchanged
by `CloseChain`; a sender may hold rejection permissions; validator
fallback rounds are not in the consensus model), so eventual certification
of a refund block is a hypothesis, not a theorem; the execution of the
bounce at the sender, which is a normal delivery covered by
`Node.eventual_inbox_consistency`; grant refunds of non-tracked messages.
-/

namespace Linera

variable {Payload : Type*}

/-! ### Inboxes: non-skippable bundles are never jumped over -/

namespace Inbox

variable [DecidableEq Payload]

/-- Every non-skippable delivered bundle at or below a consumed bundle was
itself consumed. -/
def NoSkip (A R : List (Bundle Payload)) : Prop :=
  ∀ b ∈ A, b.skippable = false → ∀ x ∈ R, b.cursor ≤ x.cursor → b ∈ R

omit [DecidableEq Payload] in
/-- Dropping below `c` succeeds only over skippable bundles. -/
theorem dropBelow_skippable {c : Cursor} :
    ∀ {L L' : List (Bundle Payload)}, dropBelow c L = some L' →
    ∀ a ∈ L, a.cursor < c → a ∉ L' → a.skippable = true := by
  intro L
  induction L with
  | nil => intro _ _ a ha; simp at ha
  | cons y L ih =>
    intro L' h a ha hac haL'
    rw [dropBelow] at h
    by_cases hyc : y.cursor < c
    · simp only [hyc, ite_true] at h
      split at h
      · rename_i hy
        rcases List.mem_cons.1 ha with rfl | ha
        · exact hy
        · exact ih h a ha hac haL'
      · exact absurd h (by simp)
    · simp only [hyc, ite_false, Option.some.injEq] at h
      subst h
      exact absurd ha haL'

/-- The step invariant for a delivery. -/
theorem noSkip_add {A R : List (Bundle Payload)} (_hA : Sorted A) (hR : Sorted R)
    (hN : NoSkip A R) {b : Bundle Payload} {I : Inbox Payload}
    (h : (canonical A R).add b = some I) : NoSkip (A ++ [b]) R := by
  have hab := (add_canonical hR h).1
  intro a ha hsk x hx hax
  rcases List.mem_append.1 ha with ha | ha
  · exact hN a ha hsk x hx hax
  rw [List.mem_singleton] at ha; subst ha
  -- `x` is still in the removed queue
  have hxrem : x ∈ (canonical A R).removed := by
    simp only [canonical, List.mem_filter, decide_eq_true_eq]
    exact ⟨hx, hab.trans hax⟩
  unfold add at h
  have hnl : ¬ a.cursor < (canonical A R).nextAdd := not_lt.2 hab
  simp only [hnl, ↓reduceIte] at h
  rcases hrq : (canonical A R).removed with _ | ⟨r0, rest⟩
  · rw [hrq] at hxrem; simp at hxrem
  rw [hrq] at h
  simp only at h
  have hr0 : r0 ∈ R := by
    have : r0 ∈ (canonical A R).removed := by rw [hrq]; exact List.mem_cons_self
    simp only [canonical, List.mem_filter] at this
    exact this.1
  split_ifs at h
  all_goals first
    | (rename_i hh; exact hh ▸ hr0)
    | (rename_i hh; simp [hh.2] at hsk)

omit [DecidableEq Payload] in
/-- In a sorted list whose members are all at or above `c`, a member at
`c` is its head. -/
theorem head_of_cursor_eq {L : List (Bundle Payload)} (hL : Sorted L) {c : Cursor}
    (hc : ∀ y ∈ L, c ≤ y.cursor) {a b : Bundle Payload} {rest : List (Bundle Payload)}
    (hLe : L = a :: rest) (hb : b ∈ L) (hbc : b.cursor = c) (hac : a.cursor = c) : a = b := by
  subst hLe
  rcases List.mem_cons.1 hb with rfl | hb
  · rfl
  · have := List.rel_of_pairwise_cons hL hb
    rw [hac, hbc] at this
    exact absurd this (lt_irrefl _)

/-- The step invariant for a consumption. -/
theorem noSkip_remove {A R : List (Bundle Payload)} (hA : Sorted A) (hR : Sorted R)
    (hN : NoSkip A R) {b : Bundle Payload} {I : Inbox Payload}
    (h : (canonical A R).remove b = some I) : NoSkip A (R ++ [b]) := by
  have hRb := (remove_canonical hA h).1
  intro a ha hsk x hx hax
  rcases List.mem_append.1 hx with hx | hx
  · exact List.mem_append_left _ (hN a ha hsk x hx hax)
  rw [List.mem_singleton] at hx; subst hx
  -- either `a` is below the consumed prefix (then consumed), or it is still waiting
  by_cases hlow : a.cursor < after R
  · -- `a` is at or below the last consumed bundle
    rcases List.eq_nil_or_concat R with hR0 | ⟨R', y, rfl⟩
    · subst hR0; simp [after, Cursor.lt_iff, Cursor.zero, Cursor.height, Cursor.index] at hlow
    · simp only [List.concat_eq_append] at hlow ⊢
      rw [after_append] at hlow
      have hay : a.cursor ≤ y.cursor := by
        by_contra hn
        exact absurd hlow (not_lt.2 (Cursor.lt_iff_succ_le.1 (not_le.1 hn)))
      have := hN a ha hsk y (by simp) hay
      simp only [List.concat_eq_append] at this
      exact List.mem_append_left _ this
  · have hadd : a ∈ (canonical A R).added := by
      simp only [canonical, List.mem_filter, decide_eq_true_eq]
      exact ⟨ha, not_lt.1 hlow⟩
    have hsA : Sorted (canonical A R).added := hA.filter _
    unfold remove at h
    have hnl : ¬ x.cursor < (canonical A R).nextRemove := not_lt.2 hRb
    simp only [hnl, ↓reduceIte] at h
    rcases hd : dropBelow x.cursor (canonical A R).added with _ | L'
    · rw [hd] at h; simp at h
    rw [hd] at h
    have hL' := dropBelow_eq hsA hd
    rcases lt_or_eq_of_le hax with hlt | heq
    · -- `a` is below `x` and waiting: dropping over it fails
      by_cases haL : a ∈ L'
      · rw [hL'] at haL
        simp only [List.mem_filter, decide_eq_true_eq] at haL
        exact absurd haL.2 (not_le.2 hlt)
      · rw [dropBelow_skippable hd a hadd hlt haL] at hsk; exact absurd hsk (by simp)
    · -- `a` is at `x`: it is the head of what remains, which must be `x`
      have haL : a ∈ L' := by
        rw [hL']; simp only [List.mem_filter, decide_eq_true_eq]; exact ⟨hadd, heq.ge⟩
      have hc : ∀ y ∈ L', x.cursor ≤ y.cursor := by
        intro y hy; rw [hL'] at hy; simpa using (List.of_mem_filter hy)
      rcases L' with _ | ⟨a0, rest⟩
      · simp at haL
      simp only at h
      split_ifs at h with h1
      · subst h1
        have hsL : Sorted (a0 :: rest) := by rw [hL']; exact hsA.filter _
        have := head_of_cursor_eq hsL hc rfl haL heq rfl
        rw [← this]; simp

/-- Along a succeeding run from a canonical inbox, `NoSkip` is preserved. -/
theorem run_noSkip_from (ops : List (Op Payload)) : ∀ {A R : List (Bundle Payload)},
    Sorted A → Sorted R → NoSkip A R → ∀ {I : Inbox Payload}, (canonical A R).run ops = some I →
    NoSkip (A ++ adds ops) (R ++ removes ops) := by
  induction ops with
  | nil => intro A R _ _ hN I _; simpa [adds, removes] using hN
  | cons op rest ih =>
    intro A R hA hR hN I h
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨I₁, h₁, h₂⟩ := h
    cases op with
    | add b =>
      have hN' := noSkip_add hA hR hN h₁
      obtain ⟨hb, rfl⟩ := add_canonical hR h₁
      simpa [adds, removes, List.append_assoc] using
        ih (hA.append_singleton hb) hR hN' h₂
    | remove b =>
      have hN' := noSkip_remove hA hR hN h₁
      obtain ⟨hb, rfl⟩ := remove_canonical hA h₁
      simpa [adds, removes, List.append_assoc] using
        ih hA (hR.append_singleton hb) hN' h₂

/-- **No skipping**: in a succeeding run from the empty inbox, a delivered
non-skippable bundle at or below a consumed bundle was consumed. -/
theorem run_noSkip {ops : List (Op Payload)} {I : Inbox Payload} (h : init.run ops = some I) :
    NoSkip (adds ops) (removes ops) := by
  have := run_noSkip_from ops (A := []) (R := []) List.Pairwise.nil List.Pairwise.nil
    (by intro b hb; simp at hb) (by rw [canonical_nil_nil]; exact h)
  simpa using this

/-- Consuming every waiting bundle, in order, succeeds. -/
theorem run_remove_waiting : ∀ (l : List (Bundle Payload)) (I : Inbox Payload),
    I.added = l → Sorted l → (∀ a ∈ l, I.nextRemove ≤ a.cursor) →
    (I.run (l.map Op.remove)).isSome
  | [], I, _, _, _ => by simp [run]
  | a :: rest, I, hI, hs, hc => by
    have hrem : I.remove a = some { I with added := rest, nextRemove := a.cursor.succ } := by
      unfold remove
      have : ¬ a.cursor < I.nextRemove := not_lt.2 (hc a List.mem_cons_self)
      simp only [this, ↓reduceIte, hI, dropBelow, lt_irrefl]
    simp only [List.map_cons, run, step, hrem, Option.bind_some]
    refine run_remove_waiting rest _ rfl (List.Pairwise.of_cons hs) ?_
    intro y hy
    exact Cursor.lt_iff_succ_le.1 (List.rel_of_pairwise_cons hs hy)

/-- From a canonical inbox with sorted deliveries, consuming every waiting
bundle succeeds. -/
theorem canonical_run_remove_waiting {A R : List (Bundle Payload)} (hA : Sorted A) :
    ((canonical A R).run ((canonical A R).added.map Op.remove)).isSome := by
  refine run_remove_waiting _ _ rfl (hA.filter _) ?_
  intro a ha
  simp only [canonical, List.mem_filter, decide_eq_true_eq] at ha ⊢
  exact ha.2

end Inbox

/-! ### Closure and bounces on the certified ledger -/

/-- The receipt of a rejected tracked message (`bounce_message`). -/
def Posted.bounce (m : Posted Payload) : Posted Payload := { m with kind := .bouncing }

namespace Ledger

variable {Chain Stream Payload : Type*} [DecidableEq Chain]
variable (L : Ledger Chain Stream Payload) (closes : Block Chain Stream Payload → Prop)

/-- Chain `r` is closed before height `h`: a certified block below `h`
executes `CloseChain`. -/
def Closed (r : Chain) (h : ℕ) : Prop := ∃ k < h, ∃ B, L r k = some B ∧ closes B

/-- Closed chains accept nothing: every bundle consumed by a certified
block of a closed chain is rejected (`ClosedChain`). -/
def RespectsClosure : Prop :=
  ∀ r h B, L r h = some B → Closed L closes r h → ∀ x ∈ B.incoming, x.2.2 = .reject

/-- Rejecting a tracked message bounces it: the rejecting block sends a
`Bouncing` copy to the sender (`bounce_message`). -/
def Bounces : Prop :=
  ∀ r h B, L r h = some B → ∀ x ∈ B.incoming, x.2.2 = .reject →
    ∀ m ∈ x.2.1.messages, m.kind = .tracked →
      ∃ b' : Bundle Payload, (x.1, b') ∈ B.outgoing ∧ m.bounce ∈ b'.messages

omit [DecidableEq Chain] in
/-- Closure is permanent. -/
theorem Closed.mono {r : Chain} {h h' : ℕ} (hc : Closed L closes r h) (hh : h ≤ h') :
    Closed L closes r h' := by
  obtain ⟨k, hk, B, hB, hcl⟩ := hc
  exact ⟨k, lt_of_lt_of_le hk hh, B, hB, hcl⟩

/-- A bundle consumed from `s` at height `h` is the bundle of an incoming
entry of the block. -/
theorem mem_incoming_of_receivesFrom {r s : Chain} {h : ℕ} {B : Block Chain Stream Payload}
    (hB : L r h = some B) {b : Bundle Payload} (hb : b ∈ L.receivesFrom r s h) :
    ∃ a, (s, b, a) ∈ B.incoming := by
  rw [receivesFrom_of_some L hB, Block.consumedFrom] at hb
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hb
  obtain ⟨⟨s', b', a⟩, ⟨hx, rfl⟩, rfl⟩ := hb
  exact ⟨a, hx⟩

/-- **Closed chains only reject**: a bundle consumed by a certified block
of a closed chain is consumed with the reject action. -/
theorem closed_consumed_rejected (hC : RespectsClosure L closes) {r s : Chain} {h : ℕ}
    {B : Block Chain Stream Payload} (hB : L r h = some B) (hcl : Closed L closes r h)
    {b : Bundle Payload} (hb : b ∈ L.receivesFrom r s h) : (s, b, .reject) ∈ B.incoming := by
  obtain ⟨a, ha⟩ := L.mem_incoming_of_receivesFrom hB hb
  have := hC r h B hB hcl _ ha
  simp only at this
  rwa [this] at ha

/-- **Refund on a closed chain**: every tracked message of a bundle
consumed by a closed chain bounces back to its sender, in the same
certified block. -/
theorem closed_consumed_bounces (hC : RespectsClosure L closes) (hBn : Bounces L) {r s : Chain}
    {h : ℕ} {B : Block Chain Stream Payload} (hB : L r h = some B) (hcl : Closed L closes r h)
    {b : Bundle Payload} (hb : b ∈ L.receivesFrom r s h) :
    ∀ m ∈ b.messages, m.kind = .tracked →
      ∃ b' : Bundle Payload, (s, b') ∈ B.outgoing ∧ m.bounce ∈ b'.messages :=
  fun m hm hk => hBn r h B hB _ (L.closed_consumed_rejected closes hC hB hcl hb) rfl m hm hk

variable [DecidableEq Payload]

/-- **One action**: a certified block consumes a bundle from a sender with
one action only. -/
theorem action_unique (hA : L.Accepted) {r s : Chain} {h : ℕ} {B : Block Chain Stream Payload}
    (hB : L r h = some B) {b : Bundle Payload} {a₁ a₂ : MessageAction}
    (h₁ : (s, b, a₁) ∈ B.incoming) (h₂ : (s, b, a₂) ∈ B.incoming) : a₁ = a₂ := by
  have hnd := L.receivesFrom_nodup hA hB s
  rw [receivesFrom_of_some L hB, Block.consumedFrom] at hnd
  have := List.inj_on_of_nodup_map hnd
    (List.mem_filter.2 ⟨h₁, by simp⟩) (List.mem_filter.2 ⟨h₂, by simp⟩) rfl
  simp only [Prod.mk.injEq] at this
  exact this.2.2

/-- **One fate**: a bundle of `s` is consumed by `r` at one height, with
one action; past `r`'s closure that action is reject and its tracked
messages bounce. -/
theorem fate_unique (hA : L.Accepted) {r s : Chain} {h₁ h₂ : ℕ}
    {B₁ B₂ : Block Chain Stream Payload} (hB₁ : L r h₁ = some B₁) (hB₂ : L r h₂ = some B₂)
    {b : Bundle Payload} {a₁ a₂ : MessageAction}
    (hx₁ : (s, b, a₁) ∈ B₁.incoming) (hx₂ : (s, b, a₂) ∈ B₂.incoming) :
    h₁ = h₂ ∧ a₁ = a₂ := by
  have hb : ∀ {h B a}, L r h = some B → (s, b, a) ∈ B.incoming → b ∈ L.receivesFrom r s h := by
    intro h B a hB hx
    rw [receivesFrom_of_some L hB, Block.consumedFrom]
    exact List.mem_map.2 ⟨(s, b, a), List.mem_filter.2 ⟨hx, by simp⟩, rfl⟩
  have he := L.exactly_once hA hB₁ hB₂ (hb hB₁ hx₁) (hb hB₂ hx₂)
  subst he
  rw [hB₁, Option.some.injEq] at hB₂
  subst hB₂
  exact ⟨rfl, L.action_unique hA hB₁ hx₁ hx₂⟩

end Ledger

/-! ### A validator's view: no skipping, and refunds can always be proposed -/

namespace Node

variable {Chain Stream Payload : Type*} [DecidableEq Chain] [DecidableEq Payload]
variable (L : Ledger Chain Stream Payload)

/-- **Tracked bundles are not skipped**: at any reachable view, a
delivered non-skippable bundle at or below a bundle the recipient has
consumed was itself consumed by a certified block of the recipient. -/
theorem Reach.tracked_not_skipped {N : Node Chain Payload} (hN : Reach L N) {r s : Chain}
    {b x : Bundle Payload} (hb : b ∈ L.addsUpTo s r (N.delivered s r)) (hsk : b.skippable = false)
    (hx : x ∈ L.removesUpTo r s (N.executed r)) (hbx : b.cursor ≤ x.cursor) :
    ∃ h < N.executed r, b ∈ L.receivesFrom r s h := by
  obtain ⟨ops, hrun, hadds, hrem⟩ := hN.inv L r s
  have := Inbox.run_noSkip hrun b (hadds ▸ hb) hsk x (hrem ▸ hx) hbx
  rw [hrem] at this
  simpa [Ledger.removesUpTo, List.mem_flatMap, List.mem_range] using this

/-- The block a client proposes on a closed chain: reject every pending
bundle of sender `s`, in order (`outgoing` holds the bounces). -/
def autoReject (N : Node Chain Payload) (r s : Chain) (out : List (Chain × Bundle Payload)) :
    Block Chain Stream Payload where
  incoming := (N.inboxes r s).added.map (fun b => (s, b, .reject))
  outgoing := out
  events := fun _ => []

omit [DecidableEq Payload] in
theorem autoReject_consumedFrom (N : Node Chain Payload) (r s s' : Chain)
    (out : List (Chain × Bundle Payload)) :
    (autoReject (Stream := Stream) N r s out).consumedFrom s' =
      if s' = s then (N.inboxes r s).added else [] := by
  unfold autoReject Block.consumedFrom
  split_ifs with h
  · subst h; simp [List.filter_map, Function.comp_def]
  · simp [List.filter_map, Function.comp_def, Ne.symm h]

/-- **A refund can always be proposed**: at any reachable view, the block
rejecting every pending bundle of a sender passes the cross-chain check.
Every incoming action is reject, so it also satisfies the closed-chain
rule. -/
theorem Reach.autoReject_accepts {N : Node Chain Payload} (hN : Reach L N) (r s : Chain)
    (out : List (Chain × Bundle Payload)) :
    N.Accepts r (autoReject (Stream := Stream) N r s out) ∧
      ∀ x ∈ (autoReject (Stream := Stream) N r s out).incoming, x.2.2 = .reject := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    simp only [autoReject, List.mem_map] at hx
    obtain ⟨b, hb, rfl⟩ := hx
    exact hb
  · intro s'
    rw [autoReject_consumedFrom]
    split_ifs with h
    · subst h
      obtain ⟨ops, hrun, hadds, -⟩ := hN.inv L r s'
      rw [hN.inboxes_eq L r s']
      have hA := Inbox.sorted_adds hrun
      rw [hadds] at hA
      exact Inbox.canonical_run_remove_waiting hA
    · simp [Inbox.run]
  · intro x hx
    simp only [autoReject, List.mem_map] at hx
    obtain ⟨b, -, rfl⟩ := hx
    rfl

end Node

namespace Ledger

variable {Chain Stream Payload : Type*} [DecidableEq Chain] [DecidableEq Payload]
variable (L : Ledger Chain Stream Payload)

omit [DecidableEq Chain] [DecidableEq Payload] in
/-- **Refund**: if the certified block of `r` at height `h` is the
auto-reject block built at a view `N`, every tracked message of every
bundle of `s` pending at `N` bounces back to `s` in that block. -/
theorem refund_of_autoReject (hBn : Bounces L) {r s : Chain} {h : ℕ} {N : Node Chain Payload}
    {out : List (Chain × Bundle Payload)} (hB : L r h = some (Node.autoReject N r s out))
    {b : Bundle Payload} (hb : b ∈ (N.inboxes r s).added) :
    ∀ m ∈ b.messages, m.kind = .tracked →
      ∃ b' : Bundle Payload, (s, b') ∈ out ∧ m.bounce ∈ b'.messages := by
  intro m hm hk
  have hx : (s, b, MessageAction.reject) ∈
      (Node.autoReject (Stream := Stream) N r s out).incoming := by
    simp only [Node.autoReject, List.mem_map]
    exact ⟨b, hb, rfl⟩
  exact hBn r h _ hB _ hx rfl m hm hk

end Ledger

end Linera
