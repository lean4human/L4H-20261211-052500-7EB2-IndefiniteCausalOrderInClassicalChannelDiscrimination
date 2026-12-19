import Target

def chNat7 (i x y : Fin 2) : ℕ :=
  match i, x, y with
  | 0, 0, 0 => 2
  | 0, 0, 1 => 2
  | 0, 1, 0 => 1
  | 0, 1, 1 => 3
  | 1, 0, 0 => 3
  | 1, 0, 1 => 1
  | 1, 1, 0 => 2
  | 1, 1, 1 => 2

noncomputable def chReal7 (i x y : Fin 2) : ℝ := (chNat7 i x y : ℝ) / 4

def bwX7 (y : Fin 3 → Fin 2) : Fin 3 → Fin 2
  | 0 => if y 1 = 0 ∧ y 2 = 1 then 1 else 0
  | 1 => if y 2 = 0 ∧ y 0 = 1 then 1 else 0
  | 2 => if y 0 = 0 ∧ y 1 = 1 then 1 else 0

def bwGuess7 (y : Fin 3 → Fin 2) : Fin 2 :=
  if 2 ≤ (y 0).val + (y 1).val + (y 2).val then 0 else 1

def tester7 (j : Fin 2) (x y : Fin 3 → Fin 2) : ℝ :=
  if x = bwX7 y ∧ j = bwGuess7 y then 1 else 0

def mkVec3 (a b c : Fin 2) : Fin 3 → Fin 2
  | 0 => a
  | 1 => b
  | 2 => c

lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

lemma sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Fin 2) → M) :
    Finset.univ.sum f =
      f (mkVec3 0 0 0) + f (mkVec3 0 0 1) + f (mkVec3 0 1 0) + f (mkVec3 0 1 1) +
      f (mkVec3 1 0 0) + f (mkVec3 1 0 1) + f (mkVec3 1 1 0) + f (mkVec3 1 1 1) := by
  let e : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
    { toFun := fun v => (v 0, v 1, v 2)
      invFun := fun t => mkVec3 t.1 t.2.1 t.2.2
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨a, b, c⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  change (f (mkVec3 0 0 0) + f (mkVec3 0 0 1) + (f (mkVec3 0 1 0) + f (mkVec3 0 1 1))) +
    (f (mkVec3 1 0 0) + f (mkVec3 1 0 1) + (f (mkVec3 1 1 0) + f (mkVec3 1 1 1))) = _
  abel

def pairScore7 (a0 x1 x2 y0 y1 : Fin 2) : ℕ :=
  max (chNat7 0 a0 y0 * chNat7 0 x1 y1 * chNat7 0 x2 0) (chNat7 1 a0 y0 * chNat7 1 x1 y1 * chNat7 1 x2 0) +
  max (chNat7 0 a0 y0 * chNat7 0 x1 y1 * chNat7 0 x2 1) (chNat7 1 a0 y0 * chNat7 1 x1 y1 * chNat7 1 x2 1)

def pairMax7 (a0 x1 y0 y1 : Fin 2) : ℕ :=
  max (pairScore7 a0 x1 0 y0 y1) (pairScore7 a0 x1 1 y0 y1)

lemma pairScore7_le (a0 x1 x2 y0 y1 : Fin 2) :
    pairScore7 a0 x1 x2 y0 y1 ≤ pairMax7 a0 x1 y0 y1 := by
  rcases fin2_eq_zero_or_one x2 with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma pairMax7_sum_le (a0 a10 a11 : Fin 2) :
    pairMax7 a0 a10 0 0 + pairMax7 a0 a10 0 1 + pairMax7 a0 a11 1 0 + pairMax7 a0 a11 1 1 ≤ 88 := by
  fin_cases a0 <;> fin_cases a10 <;> fin_cases a11 <;> decide

def ordScoreFin7 (a0 a10 a11 a200 a201 a210 a211 : Fin 2) : ℕ :=
  pairScore7 a0 a10 a200 0 0 + pairScore7 a0 a10 a201 0 1 +
  pairScore7 a0 a11 a210 1 0 + pairScore7 a0 a11 a211 1 1

lemma ordScoreFin7_le (a0 a10 a11 a200 a201 a210 a211 : Fin 2) :
    ordScoreFin7 a0 a10 a11 a200 a201 a210 a211 ≤ 88 := by
  have h00 := pairScore7_le a0 a10 a200 0 0
  have h01 := pairScore7_le a0 a10 a201 0 1
  have h10 := pairScore7_le a0 a11 a210 1 0
  have h11 := pairScore7_le a0 a11 a211 1 1
  have hsum := pairMax7_sum_le a0 a10 a11
  unfold ordScoreFin7
  omega

lemma tester7_norm (D : Fin 3 → Fin 2 → Fin 2 → ℝ)
    (hD : ∀ t : Fin 3, (∀ x y, 0 ≤ D t x y) ∧ (∀ x, Finset.univ.sum (D t x) = 1)) :
    (Finset.univ.sum fun j : Fin 2 =>
      Finset.univ.sum fun x : Fin 3 → Fin 2 =>
        Finset.univ.sum fun y : Fin 3 → Fin 2 =>
          tester7 j x y * (Finset.univ.prod fun t : Fin 3 => D t (x t) (y t))) = 1 := by
  have hswap : (Finset.univ.sum fun j : Fin 2 =>
      Finset.univ.sum fun x : Fin 3 → Fin 2 =>
        Finset.univ.sum fun y : Fin 3 → Fin 2 =>
          tester7 j x y * (Finset.univ.prod fun t : Fin 3 => D t (x t) (y t))) =
      Finset.univ.sum fun y : Fin 3 → Fin 2 =>
        Finset.univ.prod fun t : Fin 3 => D t (bwX7 y t) (y t) := by
    rw [Finset.sum_comm]
    trans (Finset.univ.sum fun x : Fin 3 → Fin 2 =>
      Finset.univ.sum fun y : Fin 3 → Fin 2 =>
        Finset.univ.sum fun j : Fin 2 =>
          tester7 j x y * (Finset.univ.prod fun t : Fin 3 => D t (x t) (y t)))
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (bwX7 y)]
    · rw [Finset.sum_eq_single (bwGuess7 y)]
      · simp [tester7]
      · intro j _ hj; simp [tester7, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro j _
      simp [tester7, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hswap, sum_fin3_bool]
  have h1 : ∀ (t : Fin 3) (x : Fin 2), D t x 1 = 1 - D t x 0 := by
    intro t x
    have hs := (hD t).2 x
    rw [Fin.sum_univ_two] at hs
    linarith
  simp only [Fin.prod_univ_three, bwX7, mkVec3, h1]
  norm_num
  ring

lemma tester7_score :
    (Finset.univ.sum fun i : Fin 2 =>
      ((1 : ℝ) / 2) * (Finset.univ.sum fun x : Fin 3 → Fin 2 =>
        Finset.univ.sum fun y : Fin 3 → Fin 2 =>
          tester7 i x y * (Finset.univ.prod fun t : Fin 3 => chReal7 i (x t) (y t)))) =
      (89 : ℝ) / 128 := by
  have h1 : (Finset.univ.sum fun i : Fin 2 =>
      ((1 : ℝ) / 2) * (Finset.univ.sum fun x : Fin 3 → Fin 2 =>
        Finset.univ.sum fun y : Fin 3 → Fin 2 =>
          tester7 i x y * (Finset.univ.prod fun t : Fin 3 => chReal7 i (x t) (y t)))) =
      ((1 : ℝ) / 2) * (Finset.univ.sum fun y : Fin 3 → Fin 2 =>
        Finset.univ.prod fun t : Fin 3 => chReal7 (bwGuess7 y) (bwX7 y t) (y t)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    trans (Finset.univ.sum fun x : Fin 3 → Fin 2 =>
      Finset.univ.sum fun y : Fin 3 → Fin 2 =>
        Finset.univ.sum fun i : Fin 2 =>
          tester7 i x y * (Finset.univ.prod fun t : Fin 3 => chReal7 i (x t) (y t)))
    · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (bwX7 y)]
    · rw [Finset.sum_eq_single (bwGuess7 y)]
      · simp [tester7]
      · intro j _ hj; simp [tester7, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro j _
      simp [tester7, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, sum_fin3_bool]
  simp only [Fin.prod_univ_three, bwX7, bwGuess7, mkVec3, chReal7, chNat7]
  norm_num

lemma ord_bound7 (query : (t : Fin 3) → (Fin t.val → Fin 2) → Fin 2)
    (guess : (Fin 3 → Fin 2) → Fin 2) :
    (Finset.univ.sum fun i : Fin 2 =>
      ((1 : ℝ) / 2) * (Finset.univ.sum fun y : Fin 3 → Fin 2 =>
        if guess y = i then
          Finset.univ.prod fun t : Fin 3 =>
            chReal7 i (query t (fun s => y ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (y t)
        else 0)) ≤ (11 : ℝ) / 16 := by
  have h1 : (Finset.univ.sum fun i : Fin 2 =>
      ((1 : ℝ) / 2) * (Finset.univ.sum fun y : Fin 3 → Fin 2 =>
        if guess y = i then
          Finset.univ.prod fun t : Fin 3 =>
            chReal7 i (query t (fun s => y ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (y t)
        else 0)) =
      ((1 : ℝ) / 2) * (Finset.univ.sum fun y : Fin 3 → Fin 2 =>
        Finset.univ.prod fun t : Fin 3 =>
          chReal7 (guess y) (query t (fun s => y ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (y t)) := by
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (guess y)]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  have hle : (Finset.univ.sum fun y : Fin 3 → Fin 2 =>
      Finset.univ.prod fun t : Fin 3 =>
        chReal7 (guess y) (query t (fun s => y ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (y t)) ≤
      Finset.univ.sum fun y : Fin 3 → Fin 2 =>
        max (Finset.univ.prod fun t : Fin 3 =>
              chReal7 0 (query t (fun s => y ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (y t))
            (Finset.univ.prod fun t : Fin 3 =>
              chReal7 1 (query t (fun s => y ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (y t)) := by
    refine Finset.sum_le_sum fun y _ => ?_
    rcases fin2_eq_zero_or_one (guess y) with hgy | hgy
    · rw [hgy]; exact le_max_left _ _
    · rw [hgy]; exact le_max_right _ _
  let a0 : Fin 2 := query 0 (fun s => Fin.elim0 s)
  let a10 : Fin 2 := query 1 (fun _ => 0)
  let a11 : Fin 2 := query 1 (fun _ => 1)
  let f2 (b0 b1 : Fin 2) : Fin 2 → Fin 2 := fun s => if s = 0 then b0 else b1
  let a200 : Fin 2 := query 2 (f2 0 0)
  let a201 : Fin 2 := query 2 (f2 0 1)
  let a210 : Fin 2 := query 2 (f2 1 0)
  let a211 : Fin 2 := query 2 (f2 1 1)
  have hq0 : ∀ y : Fin 3 → Fin 2,
      query 0 (fun s => y ⟨s.val, Nat.lt_trans s.isLt (by decide : (0 : Fin 3).val < 3)⟩) = a0 := by
    intro y; congr 1; funext s; exact Fin.elim0 s
  have hq1 : ∀ y : Fin 3 → Fin 2,
      query 1 (fun s => y ⟨s.val, Nat.lt_trans s.isLt (by decide : (1 : Fin 3).val < 3)⟩) =
        if y 0 = 0 then a10 else a11 := by
    intro y
    rcases fin2_eq_zero_or_one (y 0) with hy0 | hy0
    · simp only [hy0, ite_true, a10]
      congr 1; funext s; fin_cases s; exact hy0
    · simp only [hy0, show (1 : Fin 2) ≠ 0 by decide, ite_false, a11]
      congr 1; funext s; fin_cases s; exact hy0
  have hq2 : ∀ y : Fin 3 → Fin 2,
      query 2 (fun s => y ⟨s.val, Nat.lt_trans s.isLt (by decide : (2 : Fin 3).val < 3)⟩) =
        if y 0 = 0 then (if y 1 = 0 then a200 else a201) else (if y 1 = 0 then a210 else a211) := by
    intro y
    rcases fin2_eq_zero_or_one (y 0) with hy0 | hy0 <;> rcases fin2_eq_zero_or_one (y 1) with hy1 | hy1
    · simp only [hy0, hy1, ite_true, a200]
      congr 1; funext s; fin_cases s <;> simp [f2, hy0, hy1]
    · simp only [hy0, hy1, ite_true, a201, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      congr 1; funext s; fin_cases s <;> simp [f2, hy0, hy1]
    · simp only [hy0, hy1, ite_true, a210, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      congr 1; funext s; fin_cases s <;> simp [f2, hy0, hy1]
    · simp only [hy0, hy1, a211, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      congr 1; funext s; fin_cases s <;> simp [f2, hy0, hy1]
  have hterm : ∀ y : Fin 3 → Fin 2,
      max (Finset.univ.prod fun t : Fin 3 =>
            chReal7 0 (query t (fun s => y ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (y t))
          (Finset.univ.prod fun t : Fin 3 =>
            chReal7 1 (query t (fun s => y ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (y t)) =
      ((max (chNat7 0 a0 (y 0) *
              chNat7 0 (if y 0 = 0 then a10 else a11) (y 1) *
              chNat7 0 (if y 0 = 0 then (if y 1 = 0 then a200 else a201) else (if y 1 = 0 then a210 else a211)) (y 2))
            (chNat7 1 a0 (y 0) *
              chNat7 1 (if y 0 = 0 then a10 else a11) (y 1) *
              chNat7 1 (if y 0 = 0 then (if y 1 = 0 then a200 else a201) else (if y 1 = 0 then a210 else a211)) (y 2)) : ℕ) : ℝ) / 64 := by
    intro y
    simp only [Fin.prod_univ_three, hq0, hq1, hq2, chReal7]
    rw [Nat.cast_max]
    have hmul : ∀ (u v w : ℕ), ((u : ℝ) / 4) * ((v : ℝ) / 4) * ((w : ℝ) / 4) = ((u * v * w : ℕ) : ℝ) / 64 := by
      intro u v w; push_cast; ring
    rw [hmul, hmul, max_div_div_right (by norm_num : (0 : ℝ) ≤ 64)]
  have hboundNat := ordScoreFin7_le a0 a10 a11 a200 a201 a210 a211
  have hboundReal : (Finset.univ.sum fun y : Fin 3 → Fin 2 =>
      max (Finset.univ.prod fun t : Fin 3 =>
            chReal7 0 (query t (fun s => y ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (y t))
          (Finset.univ.prod fun t : Fin 3 =>
            chReal7 1 (query t (fun s => y ⟨s.val, Nat.lt_trans s.isLt t.isLt⟩)) (y t))) ≤ (88 : ℝ) / 64 := by
    simp_rw [hterm]
    rw [sum_fin3_bool]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [mkVec3, hne, ite_true, ite_false]
    have hcast : (ordScoreFin7 a0 a10 a11 a200 a201 a210 a211 : ℝ) ≤ (88 : ℝ) := by
      exact_mod_cast hboundNat
    have heq : (ordScoreFin7 a0 a10 a11 a200 a201 a210 a211 : ℝ) / 64 =
        ((max (chNat7 0 a0 0 * chNat7 0 a10 0 * chNat7 0 a200 0) (chNat7 1 a0 0 * chNat7 1 a10 0 * chNat7 1 a200 0) : ℕ) : ℝ) / 64 +
        ((max (chNat7 0 a0 0 * chNat7 0 a10 0 * chNat7 0 a200 1) (chNat7 1 a0 0 * chNat7 1 a10 0 * chNat7 1 a200 1) : ℕ) : ℝ) / 64 +
        ((max (chNat7 0 a0 0 * chNat7 0 a10 1 * chNat7 0 a201 0) (chNat7 1 a0 0 * chNat7 1 a10 1 * chNat7 1 a201 0) : ℕ) : ℝ) / 64 +
        ((max (chNat7 0 a0 0 * chNat7 0 a10 1 * chNat7 0 a201 1) (chNat7 1 a0 0 * chNat7 1 a10 1 * chNat7 1 a201 1) : ℕ) : ℝ) / 64 +
        ((max (chNat7 0 a0 1 * chNat7 0 a11 0 * chNat7 0 a210 0) (chNat7 1 a0 1 * chNat7 1 a11 0 * chNat7 1 a210 0) : ℕ) : ℝ) / 64 +
        ((max (chNat7 0 a0 1 * chNat7 0 a11 0 * chNat7 0 a210 1) (chNat7 1 a0 1 * chNat7 1 a11 0 * chNat7 1 a210 1) : ℕ) : ℝ) / 64 +
        ((max (chNat7 0 a0 1 * chNat7 0 a11 1 * chNat7 0 a211 0) (chNat7 1 a0 1 * chNat7 1 a11 1 * chNat7 1 a211 0) : ℕ) : ℝ) / 64 +
        ((max (chNat7 0 a0 1 * chNat7 0 a11 1 * chNat7 0 a211 1) (chNat7 1 a0 1 * chNat7 1 a11 1 * chNat7 1 a211 1) : ℕ) : ℝ) / 64 := by
      unfold ordScoreFin7 pairScore7
      push_cast
      ring
    rw [← heq]
    linarith
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨2, 2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ => (1 : ℝ) / 2, chReal7, tester7, (11 : ℝ) / 16, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; norm_num
  · rw [Fin.sum_univ_two]; norm_num
  · intro i
    refine ⟨fun x y => ?_, fun x => ?_⟩
    · fin_cases i <;> fin_cases x <;> fin_cases y <;> norm_num [chReal7, chNat7]
    · rw [Fin.sum_univ_two]
      fin_cases i <;> fin_cases x <;> norm_num [chReal7, chNat7]
  · intro j x y
    unfold tester7
    split_ifs <;> norm_num
  · exact tester7_norm
  · exact ord_bound7
  · rw [tester7_score]
    norm_num
