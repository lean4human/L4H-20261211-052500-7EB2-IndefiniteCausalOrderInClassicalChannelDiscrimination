import Mathlib

def wishpool_target_prop : Prop :=
  let isChannel := fun (a b : ℕ) (channel : Fin a → Fin b → ℝ) =>
    (∀ x y, 0 ≤ channel x y) ∧ (∀ x, Finset.univ.sum (channel x) = 1)
  ∃ (a b m k : ℕ), 0 < a ∧ 0 < b ∧ 0 < m ∧ 0 < k ∧
    ∃ (prior : Fin m → ℝ) (channels : Fin m → Fin a → Fin b → ℝ)
      (tester : Fin m → (Fin k → Fin a) → (Fin k → Fin b) → ℝ) (bound : ℝ),
      (∀ i, 0 ≤ prior i) ∧ Finset.univ.sum prior = 1 ∧
      (∀ i, isChannel a b (channels i)) ∧
      (∀ j x y, 0 ≤ tester j x y) ∧
      (∀ localChannels : Fin k → Fin a → Fin b → ℝ,
        (∀ t, isChannel a b (localChannels t)) →
        (Finset.univ.sum fun j =>
          Finset.univ.sum fun x =>
            Finset.univ.sum fun y =>
              tester j x y * (Finset.univ.prod fun t => localChannels t (x t) (y t))) = 1) ∧
      (∀ (query : (t : Fin k) → (Fin t.val → Fin b) → Fin a)
        (guess : (Fin k → Fin b) → Fin m),
        (Finset.univ.sum fun i =>
          prior i * (Finset.univ.sum fun y =>
            if guess y = i then
              Finset.univ.prod fun t =>
                channels i (query t (fun s => y ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (y t)
            else 0)) ≤ bound) ∧
      bound < (Finset.univ.sum fun i =>
        prior i * (Finset.univ.sum fun x =>
          Finset.univ.sum fun y =>
            tester i x y * (Finset.univ.prod fun t => channels i (x t) (y t))))
