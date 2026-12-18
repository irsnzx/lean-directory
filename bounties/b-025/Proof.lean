import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  -- Key arithmetic step: m * x ≤ a * S implies m * (x + a) ≤ (S + m) * a.
  have key : ∀ m x a S : Nat, m * x ≤ a * S → m * (x + a) ≤ (S + m) * a := by
    intro m x a S h
    have e1 : m * (x + a) = m * x + m * a := Nat.mul_add m x a
    have e2 : (S + m) * a = S * a + m * a := Nat.add_mul S m a
    have e3 : a * S = S * a := Nat.mul_comm a S
    omega
  by_cases hs : p.shares = 0
  · obtain ⟨hr0, hr1⟩ := hempty hs
    simp only [addLiq, removeLiq, hs, ite_true, Nat.min_self, hr0, hr1, Nat.zero_add]
    exact ⟨Nat.div_le_of_le_mul (Nat.le_refl _), Nat.div_le_of_le_mul (Nat.le_refl _)⟩
  · simp only [addLiq, removeLiq, hs, ite_false]
    generalize hm : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) = m
    have hm0 : m ≤ a0 * p.shares / p.r0 := hm ▸ Nat.min_le_left _ _
    have hm1 : m ≤ a1 * p.shares / p.r1 := hm ▸ Nat.min_le_right _ _
    have hle0 : m * p.r0 ≤ a0 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul_right p.r0 hm0) (Nat.div_mul_le_self _ _)
    have hle1 : m * p.r1 ≤ a1 * p.shares :=
      Nat.le_trans (Nat.mul_le_mul_right p.r1 hm1) (Nat.div_mul_le_self _ _)
    have hmin : min m (p.shares + m) = m :=
      Nat.min_eq_left (Nat.le_add_left m p.shares)
    rw [hmin]
    exact ⟨Nat.div_le_of_le_mul (key m p.r0 a0 p.shares hle0),
      Nat.div_le_of_le_mul (key m p.r1 a1 p.shares hle1)⟩
