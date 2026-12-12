import Mathlib

def wishpoolCyclePower (n s : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ (SimpleGraph.cycleGraph n).edist x y ≤ (s : ℕ∞)
  symm.symm x y h := ⟨h.1.symm, by simpa only [SimpleGraph.edist_comm] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

noncomputable def wishpoolCyclePowerEdgeCount {n : ℕ} (s : ℕ) (U : Finset (Fin n)) : ℕ :=
  Nat.card (((wishpoolCyclePower n s).induce (U : Set (Fin n))).edgeSet)

def wishpoolCyclePowerSmallerSide {n : ℕ} (U : Finset (Fin n)) : Finset (Fin n) :=
  if U.card ≤ Uᶜ.card then U else Uᶜ

def wishpoolCyclePowerSignedOffsets {n : ℕ} (s : ℕ) (U : Finset (Fin n)) : Prop :=
  ∃ a : Fin n, ∃ P Q : Finset (Fin n),
    (∀ p ∈ P, 0 < p.val ∧ p.val ≤ s) ∧
    (∀ q ∈ Q, 0 < q.val ∧ q.val ≤ s) ∧
    P.card + Q.card = U.card - 1 ∧
    U = insert a (P.image (fun p => a + p) ∪ Q.image (fun q => a - q)) ∧
    ∀ p ∈ P, ∀ q ∈ Q, p.val + q.val ≤ s ∨ n - s ≤ p.val + q.val

def wishpoolCyclePowerIsInterval {n : ℕ} (U : Finset (Fin n)) : Prop :=
  U = ∅ ∨ ∃ a : Fin n, ∀ x : Fin n, x ∈ U ↔ (x - a).val < U.card

def wishpool_target_prop : Prop :=
  ∀ n s k : ℕ, 0 < s → s < n → 0 < k → k ≤ n →
    ∀ U : Finset (Fin n), U.card = k →
      ((∀ V : Finset (Fin n), V.card = k →
        wishpoolCyclePowerEdgeCount s V ≤ wishpoolCyclePowerEdgeCount s U) ↔
        if n ≤ 2 * s + 1 then True
        else if (wishpoolCyclePowerSmallerSide U).card ≤ s + 1 then
          wishpoolCyclePowerSmallerSide U = ∅ ∨
            wishpoolCyclePowerSignedOffsets s (wishpoolCyclePowerSmallerSide U)
        else wishpoolCyclePowerIsInterval U)
