import RanMagma.Framework

/-!
# Pleccative numbers

The *pleccative line* is the infinite tripod: three rays (positive, negative, pleccative)
glued at `0`. We realise it as the three nonnegative coordinate half-axes of `ℝ³`:
arm `0` is positive, arm `1` negative, arm `2` pleccative, and `Pi.single i s` is the number
at distance `s` along arm `i`. The metric is the sup metric of `ℝ³`; it induces the same
topology as the radial tree metric.

Addition is `x + y = ρ (x + y)`, where `ρ : ℝ³ → tripod` subtracts the median coordinate and
takes positive parts. On points this is the cancellation rule: on one arm, add as usual; on
two different arms, the larger magnitude wins and keeps the difference.

## Main results

* `pleccative : RanInvertibleAddMagma Plec`: pleccatives are an example of the framework
  (Polish, ANR via Tietze, continuous unital addition, Ran-continuous inverses).
* `pt_add_pt`: a number plus its counterpart on another arm is `0`, so every nonzero
  number has two opposites.
* `lipschitz_ιP`: the inverse map is 1-Lipschitz for the Hausdorff metric.
* `add_comm'`: commutativity.
* `line_add`, `assoc_on_line`: on each of the three lines through `0` the addition is
  ordinary addition.
* `diassociative`, `left_alternative`, `right_alternative`, `flexible`,
  `power_associative`.
* `not_associative`: `(1 + (-1)) + |1 ≠ 1 + ((-1) + |1)`.
* `one_plec_five`, `not_add_right_injective`: `1|5 = |4 = -1|5`, so no division.
* `nsmulP_add`, `add_nsmulP`, `mul_nsmulP`, `one_nsmulP`, `zero_nsmulP`, `nsmulP_zero`:
  the ℕ-semimodule laws for repeated sums.
* `MagmaSemibimodule ℕ Plec`: pleccatives form an `ℕ`-semibimodule (right action
  `x • r = r • x`).
* `not_moufang₁` … `not_moufang₄`: all four Moufang identities fail. Each counterexample
  uses all three signs; with at most two signs they hold, by diassociativity.

## Not formalized here

* The tree metric and the `ℓ¹`-Lipschitz bound for the addition.
* That no continuous associative structure can have its unit at the branch point, and
  that inverses near `0` are never unique.
* That this addition is the unique one restricting to ordinary addition on each line.
-/

open Set Topology TopologicalSpace Metric

namespace Pleccative

open RanMagma

noncomputable section

/-- Ambient space `ℝ³` with the sup metric. -/
abbrev V := Fin 3 → ℝ

/-- The tripod: the three nonnegative coordinate half-axes of `ℝ³`. -/
def tripod : Set V := {v | (∀ i, 0 ≤ v i) ∧ ∀ i j, i ≠ j → v i = 0 ∨ v j = 0}

/-- Median of three reals. -/
def med (a b c : ℝ) : ℝ := max (min a b) (min (max a b) c)

/-- The median of the coordinates. -/
def medV (v : V) : ℝ := med (v 0) (v 1) (v 2)

/-- Retraction `ℝ³ → tripod`: subtract the median, take positive parts. -/
def ρ (v : V) : V := fun i => max (v i - medV v) 0

lemma pair_le_med (v : V) (i j : Fin 3) (h : i ≠ j) : v i ≤ medV v ∨ v j ≤ medV v := by
  have h01 : min (v 0) (v 1) ≤ medV v := le_max_left _ _
  have h02 : min (v 0) (v 2) ≤ medV v :=
    (min_le_min (le_max_left _ _) le_rfl).trans (le_max_right _ _)
  have h12 : min (v 1) (v 2) ≤ medV v :=
    (min_le_min (le_max_right _ _) le_rfl).trans (le_max_right _ _)
  fin_cases i <;> fin_cases j <;> simp at h <;> simp only [min_le_iff] at h01 h02 h12 <;>
    first | exact h01 | exact h02 | exact h12 | exact h01.symm | exact h02.symm | exact h12.symm

lemma med_le_max_pair (v : V) (i j : Fin 3) (h : i ≠ j) : medV v ≤ max (v i) (v j) := by
  have h01 : medV v ≤ max (v 0) (v 1) :=
    max_le min_le_max (min_le_left _ _)
  have h02 : medV v ≤ max (v 0) (v 2) :=
    max_le ((min_le_left _ _).trans (le_max_left _ _)) ((min_le_right _ _).trans (le_max_right _ _))
  have h12 : medV v ≤ max (v 1) (v 2) :=
    max_le ((min_le_right _ _).trans (le_max_left _ _)) ((min_le_right _ _).trans (le_max_right _ _))
  fin_cases i <;> fin_cases j <;> simp at h <;>
    first | exact h01 | exact h02 | exact h12 | (rw [max_comm]; first | exact h01 | exact h02 | exact h12)

lemma ρ_mem (v : V) : ρ v ∈ tripod := by
  refine ⟨fun i => le_max_right _ _, fun i j h => ?_⟩
  rcases pair_le_med v i j h with h' | h'
  · left; exact max_eq_right (by linarith)
  · right; exact max_eq_right (by linarith)

lemma exists_zero_pair {v : V} (hv : v ∈ tripod) : ∃ i j, i ≠ j ∧ v i = 0 ∧ v j = 0 := by
  rcases hv.2 0 1 (by decide) with h01 | h01
  · rcases hv.2 1 2 (by decide) with h12 | h12
    · exact ⟨0, 1, by decide, h01, h12⟩
    · exact ⟨0, 2, by decide, h01, h12⟩
  · rcases hv.2 0 2 (by decide) with h02 | h02
    · exact ⟨0, 1, by decide, h02, h01⟩
    · exact ⟨1, 2, by decide, h01, h02⟩

lemma medV_of_mem {v : V} (hv : v ∈ tripod) : medV v = 0 := by
  obtain ⟨i, j, hij, hi, hj⟩ := exists_zero_pair hv
  have h1 := med_le_max_pair v i j hij
  rw [hi, hj, max_self] at h1
  have h2 : 0 ≤ medV v := (le_min (hv.1 0) (hv.1 1)).trans (le_max_left _ _)
  linarith

lemma ρ_of_mem {v : V} (hv : v ∈ tripod) : ρ v = v := by
  funext i
  simp [ρ, medV_of_mem hv, hv.1 i]

lemma continuous_ρ : Continuous ρ := by
  unfold ρ medV med
  fun_prop

lemma isClosed_tripod : IsClosed tripod := by
  have h1 : IsClosed {v : V | ∀ i, 0 ≤ v i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {v : V | ∀ i j, i ≠ j → v i = 0 ∨ v j = 0} := by
    simp only [Set.ofPred_forall, Set.ofPred_or]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply j) continuous_const)
  exact h1.inter h2

/-- Pleccative numbers. -/
abbrev Plec := ↥tripod

instance : Zero Plec := ⟨⟨0, fun _ => le_rfl, fun _ _ _ => Or.inl rfl⟩⟩

/-- Pleccative addition: retract the vector sum onto the tripod. -/
instance : Add Plec := ⟨fun x y => ⟨ρ (x.1 + y.1), ρ_mem _⟩⟩

@[simp] lemma coe_zero : ((0 : Plec) : V) = 0 := rfl
@[simp] lemma coe_add (x y : Plec) : ((x + y : Plec) : V) = ρ (x.1 + y.1) := rfl

instance : AddZeroClass Plec where
  zero_add x := Subtype.ext (by simp [ρ_of_mem x.2])
  add_zero x := Subtype.ext (by simp [ρ_of_mem x.2])

theorem add_comm' (x y : Plec) : x + y = y + x := Subtype.ext (by simp [add_comm])

theorem continuous_add' : Continuous fun p : Plec × Plec => p.1 + p.2 :=
  (continuous_ρ.comp ((continuous_subtypeVal.comp continuous_fst).add
    (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

instance : PolishSpace Plec := isClosed_tripod.polishSpace

instance : TietzeExtension.{0, 0} Plec :=
  TietzeExtension.of_retract (Z := V) ⟨Subtype.val, continuous_subtypeVal⟩
    ⟨fun v => ⟨ρ v, ρ_mem v⟩, continuous_ρ.subtype_mk _⟩
    (by ext x : 2; simp [ρ_of_mem x.2])

theorem isANR : IsANR Plec := isANR_of_tietze Plec

/-! ### Points of the tripod -/

lemma single_mem (j : Fin 3) {s : ℝ} (hs : 0 ≤ s) : (Pi.single j s : V) ∈ tripod := by
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · by_cases h : i = j
    · subst h; simp [hs]
    · simp [h]
  · by_cases h : i = j
    · subst h; right; simp [Ne.symm hik]
    · left; simp [h]

lemma eq_single {v : V} (hv : v ∈ tripod) : ∃ i s, 0 ≤ s ∧ v = Pi.single i s := by
  by_cases h0 : v 0 = 0
  · by_cases h1 : v 1 = 0
    · exact ⟨2, v 2, hv.1 2, funext fun m => by fin_cases m <;> simp [h0, h1]⟩
    · have h2 : v 2 = 0 := (hv.2 1 2 (by decide)).resolve_left h1
      exact ⟨1, v 1, hv.1 1, funext fun m => by fin_cases m <;> simp [h0, h2]⟩
  · have h1 := (hv.2 0 1 (by decide)).resolve_left h0
    have h2 := (hv.2 0 2 (by decide)).resolve_left h0
    exact ⟨0, v 0, hv.1 0, funext fun m => by fin_cases m <;> simp [h1, h2]⟩

/-- Magnitude of a tripod point. -/
def σ (v : V) : ℝ := v 0 + v 1 + v 2

@[simp] lemma σ_single (i : Fin 3) (s : ℝ) : σ (Pi.single i s) = s := by
  fin_cases i <;> simp [σ]

lemma σ_nonneg {v : V} (hv : v ∈ tripod) : 0 ≤ σ v := by
  have := hv.1 0; have := hv.1 1; have := hv.1 2
  unfold σ; linarith

/-- The point at distance `s` along arm `j`. -/
def pt (j : Fin 3) (s : ℝ) (hs : 0 ≤ s) : Plec := ⟨Pi.single j s, single_mem j hs⟩

@[simp] lemma coe_pt (j : Fin 3) (s : ℝ) (hs : 0 ≤ s) : (pt j s hs : V) = Pi.single j s := rfl

/-- Two points at the same distance on different arms are opposites. -/
lemma ρ_single_add_single {i j : Fin 3} (hij : i ≠ j) {s : ℝ} (hs : 0 ≤ s) :
    ρ (Pi.single i s + Pi.single j s) = 0 := by
  have a1 : min s 0 = 0 := min_eq_right hs
  have a2 : min 0 s = 0 := min_eq_left hs
  have a3 : max s 0 = s := max_eq_left hs
  have a4 : max 0 s = s := max_eq_right hs
  have a5 : max (-s) 0 = 0 := max_eq_right (neg_nonpos.mpr hs)
  funext m
  fin_cases i <;> fin_cases j <;> simp at hij <;> fin_cases m <;>
    simp [ρ, medV, med, a1, a2, a3, a4, a5]

theorem pt_add_pt {i j : Fin 3} (hij : i ≠ j) {s : ℝ} (hs : 0 ≤ s) :
    pt i s hs + pt j s hs = 0 :=
  Subtype.ext (by simp [ρ_single_add_single hij hs])

/-! ### Ran inverses -/

/-- The chosen inverses of `x`: its counterparts on the arms where `x` vanishes. -/
def invSet (x : Plec) : Set Plec :=
  (fun j => pt j (σ x.1) (σ_nonneg x.2)) '' {j | x.1 j = 0}

lemma invSet_finite (x : Plec) : (invSet x).Finite := (Set.toFinite _).image _

lemma invSet_nonempty (x : Plec) : (invSet x).Nonempty := by
  obtain ⟨i, -, -, hi, -⟩ := exists_zero_pair x.2
  exact ⟨_, i, hi, rfl⟩

lemma invSet_ncard (x : Plec) : (invSet x).ncard ≤ 3 :=
  (Set.ncard_image_le (Set.toFinite _)).trans ((Set.ncard_le_card _).trans (by simp))

/-- The inverse map as a map into nonempty compact sets. -/
def ιP (x : Plec) : NonemptyCompacts Plec :=
  ⟨⟨invSet x, (invSet_finite x).isCompact⟩, invSet_nonempty x⟩

@[simp] lemma coe_ιP (x : Plec) : (ιP x : Set Plec) = invSet x := rfl

theorem add_mem_invSet (x : Plec) : ∀ y ∈ invSet x, x + y = 0 := by
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨xv, hxv⟩ := x
  obtain ⟨i, s, hs, rfl⟩ := eq_single hxv
  simp only [Set.mem_ofPred_eq] at hj
  by_cases hij : i = j
  · subst hij
    have : s = 0 := by simpa using hj
    subst this
    apply Subtype.ext
    have h0 : ρ 0 = 0 := ρ_of_mem (show (0 : V) ∈ tripod from (0 : Plec).2)
    simp [σ, h0]
  · apply Subtype.ext
    simpa using ρ_single_add_single hij hs

/-- Coordinate bounds hidden in the sup distance. -/
lemma coord_bounds (v w : V) (m : Fin 3) : -dist v w ≤ v m - w m ∧ v m - w m ≤ dist v w :=
  abs_le.mp (by simpa [Real.dist_eq] using dist_le_pi_dist v w m)

/-- Every chosen inverse of `x` is within `dist x y` of a chosen inverse of `y`. -/
lemma invSet_close (x y : Plec) : ∀ a ∈ invSet x, ∃ b ∈ invSet y, dist a b ≤ dist x y := by
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨xv, hxv⟩ := x
  obtain ⟨yv, hyv⟩ := y
  obtain ⟨i, s, hs, rfl⟩ := eq_single hxv
  obtain ⟨k, t, ht, rfl⟩ := eq_single hyv
  simp only [Set.mem_ofPred_eq] at hj
  have h0 := coord_bounds (Pi.single i s) (Pi.single k t) 0
  have h1 := coord_bounds (Pi.single i s) (Pi.single k t) 1
  have h2 := coord_bounds (Pi.single i s) (Pi.single k t) 2
  have hD : 0 ≤ dist (Pi.single i s : V) (Pi.single k t) := dist_nonneg
  by_cases hyj : (Pi.single k t : V) j = 0
  · refine ⟨_, ⟨j, hyj, rfl⟩, ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    simp only [coe_pt, σ_single]
    rw [dist_pi_le_iff hD]
    intro m
    rw [Real.dist_eq, abs_le]
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases m <;>
      simp at hj hyj h0 h1 h2 ⊢ <;> (try subst_vars) <;> constructor <;> linarith
  · have hyj1 : (Pi.single k t : V) (j + 1) = 0 := by
      fin_cases k <;> fin_cases j <;> simp at hyj ⊢
    refine ⟨_, ⟨j + 1, hyj1, rfl⟩, ?_⟩
    rw [Subtype.dist_eq, Subtype.dist_eq]
    simp only [coe_pt, σ_single]
    rw [dist_pi_le_iff hD]
    intro m
    rw [Real.dist_eq, abs_le]
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases m <;>
      simp at hj hyj h0 h1 h2 ⊢ <;> (try subst_vars) <;> constructor <;> linarith

/-- The inverse map is 1-Lipschitz for the Hausdorff metric. -/
theorem lipschitz_ιP : LipschitzWith 1 ιP := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, NNReal.coe_one, one_mul]
  exact hausdorffDist_le_of_mem_dist dist_nonneg (invSet_close x y)
    (fun b hb => by
      obtain ⟨a, ha, h⟩ := invSet_close y x b hb
      exact ⟨a, ha, by rwa [dist_comm y x] at h⟩)

theorem ranContinuous_ιP : IsRanContinuous ιP :=
  .of_bounded 3 invSet_finite invSet_ncard lipschitz_ιP.continuous

/-! ### Pleccatives are an example of the framework -/

/-- **Pleccative numbers** form a Polish ANR unital magma with Ran-continuous two-sided
inverses. -/
def pleccative : RanInvertibleAddMagma Plec where
  isMagma := ⟨inferInstance, isANR, continuous_add'⟩
  ιL := ιP
  ιR := ιP
  ranL := ranContinuous_ιP
  ranR := ranContinuous_ιP
  right_inv := add_mem_invSet
  left_inv x y hy := by rw [add_comm']; exact add_mem_invSet x y hy

/-! ### Algebra: the three lines through `0` -/

lemma fin3_cases (k m : Fin 3) : m = k ∨ m = k + 1 ∨ m = k + 2 := by
  fin_cases k <;> fin_cases m <;> decide

lemma fin3_ne1 (k : Fin 3) : k + 1 ≠ k := by fin_cases k <;> decide
lemma fin3_ne2 (k : Fin 3) : k + 2 ≠ k := by fin_cases k <;> decide
lemma fin3_ne12 (k : Fin 3) : k + 1 ≠ k + 2 := by fin_cases k <;> decide

/-- Coordinate on the line `{v | v k = 0}` (the two arms other than `k`). -/
def φ (k : Fin 3) (v : V) : ℝ := v (k + 1) - v (k + 2)

lemma medV_line {u : V} {k : Fin 3} (hk : u k = 0) (ha : 0 ≤ u (k + 1)) (hb : 0 ≤ u (k + 2)) :
    medV u = min (u (k + 1)) (u (k + 2)) := by
  fin_cases k
  · change u 0 = 0 at hk; change 0 ≤ u 1 at ha; change 0 ≤ u 2 at hb
    change max (min (u 0) (u 1)) (min (max (u 0) (u 1)) (u 2)) = min (u 1) (u 2)
    rw [hk, min_eq_left ha, max_eq_right ha, max_eq_right (le_min ha hb)]
  · change u 1 = 0 at hk; change 0 ≤ u 2 at ha; change 0 ≤ u 0 at hb
    change max (min (u 0) (u 1)) (min (max (u 0) (u 1)) (u 2)) = min (u 2) (u 0)
    rw [hk, min_eq_right hb, max_eq_left hb, max_eq_right (le_min hb ha), min_comm]
  · change u 2 = 0 at hk; change 0 ≤ u 0 at ha; change 0 ≤ u 1 at hb
    change max (min (u 0) (u 1)) (min (max (u 0) (u 1)) (u 2)) = min (u 0) (u 1)
    rw [hk, min_eq_right (le_max_of_le_left ha), max_eq_left (le_min ha hb)]

/-- On the line `{v k = 0}` the sum stays on the line, and the line coordinate `φ k` is
additive: pleccative addition is ordinary addition there. -/
theorem line_add {k : Fin 3} {x y : Plec} (hx : x.1 k = 0) (hy : y.1 k = 0) :
    (x + y).1 k = 0 ∧ φ k (x + y).1 = φ k x.1 + φ k y.1 := by
  set u : V := x.1 + y.1 with hu
  have huk : u k = 0 := by simp [hu, hx, hy]
  have ha : 0 ≤ u (k + 1) := add_nonneg (x.2.1 _) (y.2.1 _)
  have hb : 0 ≤ u (k + 2) := add_nonneg (x.2.1 _) (y.2.1 _)
  have hm := medV_line huk ha hb
  have hm0 : 0 ≤ medV u := hm ▸ le_min ha hb
  have hma : medV u ≤ u (k + 1) := hm ▸ min_le_left _ _
  have hmb : medV u ≤ u (k + 2) := hm ▸ min_le_right _ _
  refine ⟨?_, ?_⟩
  · show max (u k - medV u) 0 = 0
    rw [huk]; exact max_eq_right (by linarith)
  · show max (u (k + 1) - medV u) 0 - max (u (k + 2) - medV u) 0 = φ k x.1 + φ k y.1
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    simp only [φ, hu, Pi.add_apply]; ring

/-- `φ k` is injective on the line `{v k = 0}` of the tripod. -/
theorem line_inj {k : Fin 3} {v w : V} (hv : v ∈ tripod) (hw : w ∈ tripod) (hvk : v k = 0)
    (hwk : w k = 0) (h : φ k v = φ k w) : v = w := by
  have hv1 := hv.1 (k + 1); have hv2 := hv.1 (k + 2)
  have hw1 := hw.1 (k + 1); have hw2 := hw.1 (k + 2)
  simp only [φ] at h
  funext m
  rcases hv.2 _ _ (fin3_ne12 k) with a | a <;> rcases hw.2 _ _ (fin3_ne12 k) with b | b <;>
    rcases fin3_cases k m with rfl | rfl | rfl <;> linarith

/-- Pleccative addition is associative on each line through `0`. -/
theorem assoc_on_line {k : Fin 3} {a b c : Plec} (ha : a.1 k = 0) (hb : b.1 k = 0)
    (hc : c.1 k = 0) : a + b + c = a + (b + c) := by
  obtain ⟨hab, hφab⟩ := line_add ha hb
  obtain ⟨hbc, hφbc⟩ := line_add hb hc
  obtain ⟨habc, hφabc⟩ := line_add hab hc
  obtain ⟨habc', hφabc'⟩ := line_add ha hbc
  exact Subtype.ext <| line_inj (a + b + c).2 (a + (b + c)).2 habc habc'
    (by rw [hφabc, hφabc', hφab, hφbc]; ring)

/-- Any two pleccatives lie on a common line through `0`. -/
theorem exists_common_line (x y : Plec) : ∃ k, x.1 k = 0 ∧ y.1 k = 0 := by
  obtain ⟨xv, hxv⟩ := x
  obtain ⟨yv, hyv⟩ := y
  obtain ⟨i, s, -, rfl⟩ := eq_single hxv
  obtain ⟨j, t, -, rfl⟩ := eq_single hyv
  fin_cases i <;> fin_cases j
  exacts [⟨1, by simp, by simp⟩,
    ⟨2, by simp, by simp⟩,
    ⟨1, by simp, by simp⟩,
    ⟨2, by simp, by simp⟩,
    ⟨0, by simp, by simp⟩,
    ⟨0, by simp, by simp⟩,
    ⟨1, by simp, by simp⟩,
    ⟨0, by simp, by simp⟩,
    ⟨0, by simp, by simp⟩]

/-- The submagma generated by two elements. -/
inductive Gen (x y : Plec) : Plec → Prop
  | left : Gen x y x
  | right : Gen x y y
  | add {a b : Plec} : Gen x y a → Gen x y b → Gen x y (a + b)

lemma Gen.on_line {x y : Plec} {k : Fin 3} (hx : x.1 k = 0) (hy : y.1 k = 0) {z : Plec}
    (hz : Gen x y z) : z.1 k = 0 := by
  induction hz with
  | left => exact hx
  | right => exact hy
  | add _ _ iha ihb => exact (line_add iha ihb).1

/-- **Diassociativity**: the submagma generated by any two pleccatives is associative. -/
theorem diassociative (x y : Plec) {a b c : Plec} (ha : Gen x y a) (hb : Gen x y b)
    (hc : Gen x y c) : a + b + c = a + (b + c) := by
  obtain ⟨k, hx, hy⟩ := exists_common_line x y
  exact assoc_on_line (ha.on_line hx hy) (hb.on_line hx hy) (hc.on_line hx hy)

theorem left_alternative (x y : Plec) : x + x + y = x + (x + y) :=
  diassociative x y .left .left .right

theorem right_alternative (x y : Plec) : y + x + x = y + (x + x) :=
  diassociative x y .right .left .left

theorem flexible (x y : Plec) : x + y + x = x + (y + x) :=
  diassociative x y .left .right .left

/-- Power associativity: every bracketing of sums of copies of `x` agrees, since they all
lie in the (associative) submagma generated by `x`. -/
theorem power_associative (x : Plec) {a b c : Plec} (ha : Gen x x a) (hb : Gen x x b)
    (hc : Gen x x c) : a + b + c = a + (b + c) :=
  diassociative x x ha hb hc

/-! ### Failures: associativity and cancellation -/

/-- The unit point on arm `i`. -/
def e (i : Fin 3) : Plec := pt i 1 zero_le_one

/-- `(1 + (-1)) + |1 ≠ 1 + ((-1) + |1)`: pleccative addition is not associative. -/
theorem not_associative : ¬ ∀ a b c : Plec, a + b + c = a + (b + c) := by
  intro h
  have h1 : e 0 + e 1 = 0 := pt_add_pt (by decide) zero_le_one
  have h2 : e 1 + e 2 = 0 := pt_add_pt (by decide) zero_le_one
  have := h (e 0) (e 1) (e 2)
  rw [h1, h2, zero_add, add_zero] at this
  have := congrArg (fun z : Plec => z.1 2) this
  simp [e] at this

/-- `1|5 = |4 = -1|5`: no cancellation, so no division. -/
theorem one_plec_five :
    pt 0 1 zero_le_one + pt 2 5 (by norm_num) = pt 1 1 zero_le_one + pt 2 5 (by norm_num) ∧
    pt 0 1 zero_le_one + pt 2 5 (by norm_num) = pt 2 4 (by norm_num) := by
  constructor <;> apply Subtype.ext <;> funext m <;> fin_cases m <;>
    norm_num [ρ, medV, med]

theorem not_add_right_injective :
    ¬ Function.Injective (fun x : Plec => x + pt 2 5 (by norm_num)) := by
  intro h
  have := congrArg (fun z : Plec => z.1 0) (h one_plec_five.1)
  simp at this

/-! ### Moufang identities fail -/

lemma e2_add_e2 : e 2 + e 2 = pt 2 2 (by norm_num) := by
  apply Subtype.ext; funext m; fin_cases m <;> norm_num [e, ρ, medV, med]

lemma e2_add_neg_two : e 2 + pt 1 2 (by norm_num) = e 1 := by
  apply Subtype.ext; funext m; fin_cases m <;> norm_num [e, ρ, medV, med]

lemma e_ne {i j : Fin 3} (h : i ≠ j) : e i ≠ e j := by
  intro hij
  have := congrArg (fun z : Plec => z.1 i) hij
  simp [e, h.symm] at this

lemma e_add_e {i j : Fin 3} (h : i ≠ j) : e i + e j = 0 := pt_add_pt h zero_le_one

/-- Moufang identity M1, `z + (x + (z + y)) = ((z + x) + z) + y`, fails:
`x = 1, y = -2, z = |1`. -/
theorem not_moufang₁ : ¬ ∀ x y z : Plec, z + (x + (z + y)) = z + x + z + y := by
  intro h
  have := h (e 0) (pt 1 2 (by norm_num)) (e 2)
  rw [e2_add_neg_two, e_add_e (by decide), add_zero, e_add_e (by decide), zero_add,
    e2_add_neg_two] at this
  exact e_ne (by decide) this

/-- Moufang identity M2, `x + (z + (y + z)) = ((x + z) + y) + z`, fails:
`x = 1, y = -2, z = |1`. -/
theorem not_moufang₂ : ¬ ∀ x y z : Plec, x + (z + (y + z)) = x + z + y + z := by
  intro h
  have := h (e 0) (pt 1 2 (by norm_num)) (e 2)
  rw [add_comm' (pt 1 2 _) (e 2), e2_add_neg_two, e_add_e (by decide), add_zero,
    e_add_e (by decide), zero_add, add_comm' (pt 1 2 _) (e 2), e2_add_neg_two] at this
  exact e_ne (by decide) this

/-- Moufang identity M3, `(z + x) + (y + z) = (z + (x + y)) + z`, fails:
`x = 1, y = -1, z = |1`. -/
theorem not_moufang₃ : ¬ ∀ x y z : Plec, z + x + (y + z) = z + (x + y) + z := by
  intro h
  have := h (e 0) (e 1) (e 2)
  rw [e_add_e (by decide), e_add_e (by decide), e_add_e (by decide), add_zero, add_zero,
    e2_add_e2] at this
  have := congrArg (fun z : Plec => z.1 2) this
  simp at this

/-- Moufang identity M4, `(z + x) + (y + z) = z + ((x + y) + z)`, fails:
`x = 1, y = -1, z = |1`. -/
theorem not_moufang₄ : ¬ ∀ x y z : Plec, z + x + (y + z) = z + (x + y + z) := by
  intro h
  have := h (e 0) (e 1) (e 2)
  rw [e_add_e (by decide), e_add_e (by decide), e_add_e (by decide), add_zero, zero_add,
    e2_add_e2] at this
  have := congrArg (fun z : Plec => z.1 2) this
  simp at this

/-! ### Repeated sums -/

/-- `n • x = x + x + ⋯ + x` (`n` copies, left-nested; `0 • x = 0`). -/
def nsmulP : ℕ → Plec → Plec
  | 0, _ => 0
  | n + 1, x => nsmulP n x + x

instance : SMul ℕ Plec := ⟨nsmulP⟩

@[simp] lemma zero_nsmulP (x : Plec) : (0 : ℕ) • x = 0 := rfl
lemma succ_nsmulP (n : ℕ) (x : Plec) : (n + 1) • x = n • x + x := rfl

/-- Repeated sums stay on the line of `x`, and the line coordinate scales by `n`. -/
theorem nsmulP_line {k : Fin 3} {x : Plec} (hx : x.1 k = 0) (n : ℕ) :
    (n • x).1 k = 0 ∧ φ k (n • x).1 = n * φ k x.1 := by
  induction n with
  | zero => simp [φ]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := line_add ih.1 hx
    rw [succ_nsmulP]
    exact ⟨h1, by rw [h2, ih.2]; push_cast; ring⟩

/-- `(x + y) + (x + y) + ⋯ = (x + x + ⋯) + (y + y + ⋯)`. -/
theorem nsmulP_add (n : ℕ) (x y : Plec) : n • (x + y) = n • x + n • y := by
  obtain ⟨k, hx, hy⟩ := exists_common_line x y
  obtain ⟨hxy, hφxy⟩ := line_add hx hy
  obtain ⟨h1, h1φ⟩ := nsmulP_line hxy n
  obtain ⟨h2, h2φ⟩ := nsmulP_line hx n
  obtain ⟨h3, h3φ⟩ := nsmulP_line hy n
  obtain ⟨h4, h4φ⟩ := line_add h2 h3
  exact Subtype.ext <| line_inj (n • (x + y)).2 (n • x + n • y).2 h1 h4
    (by rw [h1φ, h4φ, h2φ, h3φ, hφxy]; ring)

/-- `(r + s) • x = r • x + s • x`. -/
theorem add_nsmulP (r s : ℕ) (x : Plec) : (r + s) • x = r • x + s • x := by
  obtain ⟨k, hx, -⟩ := exists_common_line x x
  obtain ⟨h1, h1φ⟩ := nsmulP_line hx (r + s)
  obtain ⟨h2, h2φ⟩ := nsmulP_line hx r
  obtain ⟨h3, h3φ⟩ := nsmulP_line hx s
  obtain ⟨h4, h4φ⟩ := line_add h2 h3
  exact Subtype.ext <| line_inj ((r + s) • x).2 (r • x + s • x).2 h1 h4
    (by rw [h1φ, h4φ, h2φ, h3φ]; push_cast; ring)

/-- `(r * s) • x = r • (s • x)`. -/
theorem mul_nsmulP (r s : ℕ) (x : Plec) : (r * s) • x = r • (s • x) := by
  obtain ⟨k, hx, -⟩ := exists_common_line x x
  obtain ⟨h1, h1φ⟩ := nsmulP_line hx (r * s)
  obtain ⟨h2, h2φ⟩ := nsmulP_line hx s
  obtain ⟨h3, h3φ⟩ := nsmulP_line h2 r
  exact Subtype.ext <| line_inj ((r * s) • x).2 (r • (s • x)).2 h1 h3
    (by rw [h1φ, h3φ, h2φ]; push_cast; ring)

/-- `1 • x = x`. -/
@[simp] theorem one_nsmulP (x : Plec) : (1 : ℕ) • x = x := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, succ_nsmulP, zero_nsmulP, zero_add]

/-- `r • 0 = 0`. -/
@[simp] theorem nsmulP_zero (r : ℕ) : r • (0 : Plec) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [succ_nsmulP, ih, add_zero]

/-! ### Pleccatives as an `ℕ`-semibimodule -/

/-- Right action `x • r := r • x` (ℕ is commutative). -/
instance : SMul ℕᵐᵒᵖ Plec := ⟨fun r x => r.unop • x⟩

@[simp] lemma op_smul_eq (r : ℕ) (x : Plec) : MulOpposite.op r • x = r • x := rfl

/-- **Pleccatives form an `ℕ`-semibimodule.** -/
instance : MagmaSemibimodule ℕ Plec where
  smul_add := nsmulP_add
  add_smul := add_nsmulP
  mul_smul := mul_nsmulP
  one_smul := one_nsmulP
  zero_smul := zero_nsmulP
  smul_zero := nsmulP_zero
  op_smul_add r x y := by simp only [op_smul_eq]; exact nsmulP_add r x y
  op_add_smul r s x := by simp only [op_smul_eq]; exact add_nsmulP r s x
  op_mul_smul r s x := by simp only [op_smul_eq]; rw [mul_comm]; exact mul_nsmulP s r x
  op_one_smul x := by simp only [op_smul_eq]; exact one_nsmulP x
  op_zero_smul x := by simp only [op_smul_eq]; exact zero_nsmulP x
  op_smul_zero r := by simp only [op_smul_eq]; exact nsmulP_zero r
  smul_comm r s x := by
    simp only [op_smul_eq]; rw [← mul_nsmulP, ← mul_nsmulP, mul_comm]

end

end Pleccative
