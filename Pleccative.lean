module

public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Basic

public import RanMagma.Framework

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
* `MagmaSemiBiModuleSingleSemiring R Plec` for `R = ℕ`, `ℚ≥0`, `ℝ≥0`: pleccatives form an
  `R`-semibimodule (right action `x • r = r • x`).
* `not_moufang₁` … `not_moufang₄`: all four Moufang identities fail. Each counterexample
  uses all three signs; with at most two signs they hold, by diassociativity.

## Not formalized here

* The tree metric and the `ℓ¹`-Lipschitz bound for the addition.
* That no continuous associative structure can have its unit at the branch point, and
  that inverses near `0` are never unique.
* That this addition is the unique one restricting to ordinary addition on each line.
-/

@[expose] public section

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

lemma nsmulP_pt (m : ℕ) (i : Fin 3) (s : ℝ) (hs : 0 ≤ s) :
    nsmulP m (pt i s hs) = pt i ((m : ℝ) * s) (by positivity) := by
  let k := i + 1
  have hk : (pt i s hs).1 k = 0 := by
    simp [k, pt]
  obtain ⟨hmk, hφ⟩ := nsmulP_line hk m
  have htk : (pt i ((m : ℝ) * s) (by positivity)).1 k = 0 := by
    simp [k, pt]
  have hφ' : φ k (pt i ((m : ℝ) * s) (by positivity)).1 =
      (m : ℝ) * φ k (pt i s hs).1 := by
    dsimp [φ, pt, k]
    fin_cases i <;> simp
  change φ k (nsmulP m (pt i s hs)).1 =
    (m : ℝ) * φ k (pt i s hs).1 at hφ
  exact Subtype.ext <| line_inj (nsmulP m (pt i s hs)).2
    (pt i ((m : ℝ) * s) (by positivity)).2 hmk htk (by rw [hφ, hφ'])

lemma continuous_nsmulP (m : ℕ) : Continuous (nsmulP m) := by
  induction m with
  | zero => simpa [nsmulP] using (continuous_const : Continuous fun _ : Plec => (0 : Plec))
  | succ m ih =>
    exact (continuous_add'.comp (ih.prodMk continuous_id)).congr fun x => by simp [nsmulP]

lemma nsmulP_bijective {m : ℕ} (hm : m ≠ 0) : Function.Bijective (nsmulP m) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  constructor
  · intro x y hxy
    obtain ⟨k, hxk, hyk⟩ := exists_common_line x y
    obtain ⟨_, hφx⟩ := nsmulP_line hxk m
    obtain ⟨_, hφy⟩ := nsmulP_line hyk m
    change φ k (nsmulP m x).1 = (m : ℝ) * φ k x.1 at hφx
    change φ k (nsmulP m y).1 = (m : ℝ) * φ k y.1 at hφy
    have hφ : φ k x.1 = φ k y.1 := by
      have h := congrArg (fun z : Plec => φ k z.1) hxy
      rw [hφx, hφy] at h
      exact mul_left_cancel₀ hmR h
    exact Subtype.ext (line_inj x.2 y.2 hxk hyk hφ)
  · intro y
    obtain ⟨i, s, hs, hy⟩ := eq_single y.2
    refine ⟨pt i (s / (m : ℝ)) (by positivity), ?_⟩
    have hmul : (m : ℝ) * (s / (m : ℝ)) = s := by field_simp
    have hscaled : nsmulP m (pt i (s / (m : ℝ)) (by positivity)) = pt i s hs := by
      apply Subtype.ext
      rw [nsmulP_pt]
      change (Pi.single i ((m : ℝ) * (s / (m : ℝ))) : V) = (Pi.single i s : V)
      rw [hmul]
    exact hscaled.trans (Subtype.ext hy).symm

lemma iterate_nsmulP (m d : ℕ) (x : Plec) :
    (nsmulP m)^[d] x = nsmulP (m ^ d) x := by
  induction d with
  | zero => simp [nsmulP]
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    have hcomp : nsmulP m (nsmulP (m ^ d) x) = nsmulP (m * m ^ d) x :=
      (mul_nsmulP m (m ^ d) x).symm
    rw [hcomp, pow_succ, mul_comm]

lemma nsmulP_fixed_of_gt_one {m : ℕ} (hm : 1 < m) {x : Plec}
    (hfix : nsmulP m x = x) : x = 0 := by
  obtain ⟨i, s, hs, hx⟩ := eq_single x.2
  have hpt : x = pt i s hs := Subtype.ext hx
  rw [hpt] at hfix
  rw [nsmulP_pt] at hfix
  have hcoord := congrArg (fun z : Plec => z.1 i) hfix
  have hcoord' : (m : ℝ) * s = s := by simpa [pt] using hcoord
  have hmR : 1 < (m : ℝ) := by exact_mod_cast hm
  have hs0 : s = 0 := by nlinarith
  have hzero : pt i s hs = 0 := by
    apply Subtype.ext
    simp [pt, hs0]
  exact hpt.trans hzero

theorem nsmulP_no_cycles {m : ℕ} (hm : m ≠ 0) (x : Plec) (d : ℕ) (hd : 0 < d)
    (hperiod : ((Equiv.ofBijective (nsmulP m) (nsmulP_bijective hm)) ^ d) x = x) :
    nsmulP m x = x := by
  by_cases hm1 : m = 1
  · subst m
    change (1 : ℕ) • x = x
    exact one_nsmulP x
  have hmgt : 1 < m := by omega
  have hiter : (nsmulP m)^[d] x = x := by
    have h := hperiod
    rw [Equiv.Perm.coe_pow] at h
    change (nsmulP m)^[d] x = x at h
    exact h
  have hpowfix : nsmulP (m ^ d) x = x := by
    rw [← iterate_nsmulP m d x]
    exact hiter
  have hpowgt : 1 < m ^ d := Nat.one_lt_pow (Nat.ne_of_gt hd) hmgt
  have hxzero : x = 0 := nsmulP_fixed_of_gt_one hpowgt hpowfix
  rw [hxzero]
  exact nsmulP_zero m

/-! ### Pleccatives as an `ℕ`-semibimodule -/

/-- Right action `x • r := r • x` (ℕ is commutative). -/
instance : SMul ℕᵐᵒᵖ Plec := ⟨fun r x => r.unop • x⟩

@[simp] lemma left_right_nsmul_eq (r : ℕ) (x : Plec) : MulOpposite.op r • x = r • x := rfl

/-- **Pleccatives form an `ℕ`-semibimodule.** -/
instance : MagmaSemiBiModuleSingleSemiring ℕ Plec where
  left_smul_add := nsmulP_add
  add_left_smul := add_nsmulP
  mul_left_smul := mul_nsmulP
  one_left_smul := one_nsmulP
  zero_left_smul := zero_nsmulP
  left_smul_zero := nsmulP_zero
  right_smul_add x y r := by simp only [left_right_nsmul_eq]; exact nsmulP_add r x y
  add_right_smul x r s := by simp only [left_right_nsmul_eq]; exact add_nsmulP r s x
  mul_right_smul x r s := by simp only [left_right_nsmul_eq]; rw [mul_comm]; exact mul_nsmulP s r x
  one_right_smul x := by simp only [left_right_nsmul_eq]; exact one_nsmulP x
  zero_right_smul x := by simp only [left_right_nsmul_eq]; exact zero_nsmulP x
  right_smul_zero r := by simp only [left_right_nsmul_eq]; exact nsmulP_zero r
  smul_comm r s x := by
    simp only [left_right_nsmul_eq]; rw [← mul_nsmulP, ← mul_nsmulP, mul_comm]

end

/-! ### Scaling by Rationals -/

def rootPerm (I : Type*) (n : ℕ) (hn : 0 < n) : Equiv.Perm (I × Fin n × ℤ) where
  toFun := fun ⟨i, j, k⟩ =>
    if h : j.val + 1 < n then ⟨i, ⟨j.val + 1, h⟩, k⟩ else ⟨i, ⟨0, hn⟩, k + 1⟩
  invFun := fun ⟨i, j, k⟩ =>
    if h : 0 < j.val then ⟨i, ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.isLt⟩, k⟩
    else ⟨i, ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩, k - 1⟩
  left_inv := by
    rintro ⟨i, ⟨j, hj⟩, k⟩
    dsimp only
    split_ifs with h1 h2 h3
    · ext <;> dsimp
    · exfalso; dsimp at h2; omega
    · exfalso; dsimp at h3; omega
    · ext <;> dsimp <;> omega
  right_inv := by
    rintro ⟨i, ⟨j, hj⟩, k⟩
    dsimp only
    split_ifs with h1 h2 h3
    · ext <;> dsimp; omega
    · exfalso; dsimp at h2; omega
    · exfalso; dsimp at h3; omega
    · ext <;> dsimp <;> omega

lemma rootPerm_pow_lt (I : Type*) (n : ℕ) (hn : 0 < n) (t : ℕ) (ht : t ≤ n)
    (i : I) (j : Fin n) (k : ℤ) :
    ((rootPerm I n hn) ^ t) ⟨i, j, k⟩ =
      if h : j.val + t < n then
        ⟨i, ⟨j.val + t, h⟩, k⟩
      else
        ⟨i, ⟨j.val + t - n, by omega⟩, k + 1⟩ := by
  induction t with
  | zero =>
      simp [j.isLt]
  | succ t ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (Nat.le_of_succ_le ht)]
      by_cases h1 : j.val + t < n
      · simp only [h1, ↓reduceDIte, rootPerm, Equiv.coe_fn_mk]
        split_ifs with h2 h3
        · refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
          dsimp only; omega
        · exfalso; omega
        · exfalso; omega
        · refine Prod.ext rfl (Prod.ext (Fin.ext ?_) ?_)
          · dsimp only; omega
          · dsimp only;
      · simp only [h1, ↓reduceDIte, rootPerm, Equiv.coe_fn_mk]
        split_ifs with h2 h3
        · exfalso; omega
        · refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
          dsimp only; omega
        · exfalso; omega
        · exfalso; omega

lemma rootPerm_pow_n (I : Type*) (n : ℕ) (hn : 0 < n) (i : I) (j : Fin n) (k : ℤ) :
    ((rootPerm I n hn) ^ n) ⟨i, j, k⟩ = ⟨i, j, k + 1⟩ := by
  rw [rootPerm_pow_lt I n hn n le_rfl]
  split_ifs with h
  · exfalso; omega
  · refine Prod.ext rfl (Prod.ext (Fin.ext ?_) rfl)
    dsimp only; omega

abbrev Moving (σ : Equiv.Perm Plec) := { x : Plec // σ x ≠ x }

-- 1. `ℤ`-action on `Moving σ` via `Multiplicative ℤ`
@[instance_reducible]
def zAction (σ : Equiv.Perm Plec) : MulAction (Multiplicative ℤ) (Moving σ) where
  smul k x := ⟨(σ ^ Multiplicative.toAdd k) x.1, fun h => x.2 (by
    have hcomm : σ ((σ ^ Multiplicative.toAdd k) x.1) = (σ ^ Multiplicative.toAdd k) (σ x.1) :=
      DFunLike.congr_fun (Commute.self_zpow σ (Multiplicative.toAdd k)).eq x.1
    rw [hcomm] at h
    exact (σ ^ Multiplicative.toAdd k).injective h)⟩
  one_smul x := Subtype.ext (by
    change (σ ^ Multiplicative.toAdd (1 : Multiplicative ℤ)) x.1 = x.1
    simp)
  mul_smul k₁ k₂ x := Subtype.ext (by
    change (σ ^ Multiplicative.toAdd (k₁ * k₂)) x.1 =
      (σ ^ Multiplicative.toAdd k₁) ((σ ^ Multiplicative.toAdd k₂) x.1)
    rw [toAdd_mul, zpow_add]
    rfl)

abbrev Orbit (σ : Equiv.Perm Plec) :=
  Quotient (@MulAction.orbitRel (Multiplicative ℤ) (Moving σ) _ (zAction σ))

-- 2. Freeness on `Moving σ` from "no non-trivial finite cycles"
-- Here "no non-trivial finite cycles" means: any periodic point `(σ ^ d) x = x` for `d > 0`
-- is actually a fixed point `σ x = x` (or has period `d = 1`).
lemma h_free_of_no_cycles (σ : Equiv.Perm Plec)
    (h_no_cycles : ∀ (x : Plec) (d : ℕ), 0 < d → (σ ^ d) x = x → σ x = x)
    (x : Moving σ) (k : ℤ) (hk : (σ ^ k) x.1 = x.1) : k = 0 := by
  by_contra hne
  have hpos : 0 < k.natAbs := Int.natAbs_pos.mpr hne
  have hpow : (σ ^ k.natAbs) x.1 = x.1 := by
    rcases Int.natAbs_eq k with h | h
    · rw [← zpow_natCast, ← h]
      exact hk
    · have h1 : (σ ^ (-(k.natAbs : ℤ))) x.1 = x.1 := by
        have h' : -(k.natAbs : ℤ) = k := by omega
        rw [h']
        exact hk
      have h2 := congr_arg (σ ^ (k.natAbs : ℤ)) h1
      rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.one_apply] at h2
      rw [← zpow_natCast]
      exact h2.symm
  exact x.2 (h_no_cycles x.1 k.natAbs hpos hpow)


-- 3. Bijection `Moving σ ≃ Orbit σ × ℤ`
noncomputable def orbitEquiv (σ : Equiv.Perm Plec)
    (h_free : ∀ (x : Moving σ) (k : ℤ), (σ ^ k) x.1 = x.1 → k = 0) :
    Moving σ ≃ Orbit σ × ℤ where
  toFun x :=
    let o : Orbit σ := Quotient.mk'' x
    have hex : ∃ k : ℤ, (σ ^ k) (Quotient.out o).1 = x.1 := by
      rcases Quotient.exact (Quotient.out_eq o) with ⟨m, hm⟩
      refine ⟨-Multiplicative.toAdd m, ?_⟩
      have h1 : (σ ^ Multiplicative.toAdd m) x.1 = (Quotient.out o).1 := congr_arg Subtype.val hm
      have h2 := congr_arg (σ ^ (-Multiplicative.toAdd m)) h1
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply] at h2
      exact h2.symm

    ⟨o, Classical.choose hex⟩
  invFun := fun ⟨o, k⟩ =>
    letI := zAction σ
    Multiplicative.ofAdd k • Quotient.out o
  left_inv x := by
    dsimp only
    let o : Orbit σ := Quotient.mk'' x
    have hex : ∃ k : ℤ, (σ ^ k) (Quotient.out o).1 = x.1 := by
      rcases Quotient.exact (Quotient.out_eq o) with ⟨m, hm⟩
      refine ⟨-Multiplicative.toAdd m, ?_⟩
      have h1 : (σ ^ Multiplicative.toAdd m) x.1 = (Quotient.out o).1 := congr_arg Subtype.val hm
      have h2 := congr_arg (σ ^ (-Multiplicative.toAdd m)) h1
      rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply] at h2
      exact h2.symm

    exact Subtype.ext (Classical.choose_spec hex)
  right_inv := by
    rintro ⟨o, k⟩
    dsimp only
    let := zAction σ
    set y : Moving σ := Multiplicative.ofAdd k • Quotient.out o
    have ho : Quotient.mk'' y = o := by
      calc Quotient.mk'' y = Quotient.mk'' (Quotient.out o) :=
            @Quotient.sound _ (@MulAction.orbitRel (Multiplicative ℤ) (Moving σ) _ (zAction σ))
              y (Quotient.out o) ⟨Multiplicative.ofAdd k, rfl⟩
        _ = o := Quotient.out_eq o
    refine Prod.ext ho ?_
    -- Show the chosen `k'` for `y` equals `k` by freeness
    generalize_proofs hex
    set k' : ℤ := Classical.choose hex
    have hk' : (σ ^ k') (Quotient.out (Quotient.mk'' y)).1 = y.1 :=
      Classical.choose_spec hex
    rw [ho] at hk'
    have hy : y.1 = (σ ^ k) (Quotient.out o).1 := rfl
    rw [hy] at hk'
    have hdiff : (σ ^ (k' - k)) (Quotient.out o).1 = (Quotient.out o).1 := by
      rw [sub_eq_add_neg, add_comm, zpow_add, Equiv.Perm.mul_apply]
      have h1 := congr_arg (σ ^ (-k)) hk'
      conv_rhs at h1 => rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
      exact h1
    have := h_free (Quotient.out o) (k' - k) hdiff
    dsimp only
    omega


-- 4. Intertwining property: `σ` on `Moving σ` corresponds to `(o, k) ↦ (o, k + 1)`
lemma orbitEquiv_apply_sigma (σ : Equiv.Perm Plec)
    (h_free : ∀ (x : Moving σ) (k : ℤ), (σ ^ k) x.1 = x.1 → k = 0)
    (x : Moving σ) :
    orbitEquiv σ h_free ⟨σ x.1, fun h => x.2 (σ.injective h)⟩ =
      ((orbitEquiv σ h_free x).1, (orbitEquiv σ h_free x).2 + 1) := by
  apply (orbitEquiv σ h_free).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  have hx : ((orbitEquiv σ h_free).symm (orbitEquiv σ h_free x)).1 = x.1 :=
    congr_arg Subtype.val ((orbitEquiv σ h_free).symm_apply_apply x)
  dsimp [orbitEquiv] at hx ⊢
  rw [← ofAdd_add]
  change σ x.1 = (σ ^ Multiplicative.toAdd (Multiplicative.ofAdd (Classical.choose _ + 1)))
    (Quotient.out (Quotient.mk'' x)).1
  rw [toAdd_ofAdd, add_comm, zpow_add, Equiv.Perm.mul_apply, zpow_one]
  congr 1; exact hx.symm

-- 1. General helper: if `#(Orbit σ) = 𝔠`, then `Nonempty (Orbit σ ≃ Orbit σ × Fin n)`
lemma nonempty_orbit_equiv_of_continuum (σ : Equiv.Perm Plec) (n : ℕ) (hn : 0 < n)
    (hcard : Cardinal.mk (Orbit σ) = Cardinal.continuum) :
    Nonempty (Orbit σ ≃ Orbit σ × Fin n) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hcard, Cardinal.mk_fintype, Fintype.card_fin]
  have hn_ne : (n : Cardinal) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_le : (n : Cardinal) ≤ Cardinal.continuum :=
    Cardinal.natCast_lt_aleph0.le.trans Cardinal.aleph0_le_continuum
  exact (Cardinal.mul_eq_left Cardinal.aleph0_le_continuum hn_le hn_ne).symm

-- 2. Deduce `#(Orbit σ) = 𝔠` from `#(Moving σ) = 𝔠` (using `Moving σ ≃ Orbit σ × ℤ`)
lemma orbit_card_eq_continuum (σ : Equiv.Perm Plec)
    (h_free : ∀ (x : Moving σ) (k : ℤ), (σ ^ k) x.1 = x.1 → k = 0)
    (hM : Cardinal.mk (Moving σ) = Cardinal.continuum) :
    Cardinal.mk (Orbit σ) = Cardinal.continuum := by
  have hprod : Cardinal.mk (Orbit σ) * Cardinal.aleph0 = Cardinal.continuum := by
    calc Cardinal.mk (Orbit σ) * Cardinal.aleph0
        = Cardinal.mk (Orbit σ × ℤ) := by
          rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_int]
      _ = Cardinal.mk (Moving σ) := (Cardinal.mk_congr (orbitEquiv σ h_free)).symm
      _ = Cardinal.continuum := hM
  -- Since `ℵ₀ < 𝔠`, `#(Orbit σ)` cannot be `< 𝔠` (otherwise `#(Orbit σ) * ℵ₀ < 𝔠`),
  -- and `#(Orbit σ) ≤ #(Moving σ) = 𝔠`, so `#(Orbit σ) = 𝔠`.
  apply le_antisymm
  · calc Cardinal.mk (Orbit σ) ≤ Cardinal.mk (Moving σ) := Cardinal.mk_quotient_le
      _ = Cardinal.continuum := hM
  · by_contra hlt
    push Not at hlt
    have hmul_lt : Cardinal.mk (Orbit σ) * Cardinal.aleph0 < Cardinal.continuum :=
      Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hlt Cardinal.aleph0_lt_continuum
    rw [hprod] at hmul_lt
    exact lt_irrefl _ hmul_lt

-- 3. Combine Empty + Nonempty cases once `#(Moving σ) = 𝔠` is known when `Nonempty (Moving σ)`
lemma exists_orbit_split (σ : Equiv.Perm Plec) (n : ℕ) (hn : 0 < n)
    (h_free : ∀ (x : Moving σ) (k : ℤ), (σ ^ k) x.1 = x.1 → k = 0)
    (h_nonempty_continuum : Nonempty (Moving σ) → Cardinal.mk (Moving σ) = Cardinal.continuum) :
    Nonempty (Orbit σ ≃ Orbit σ × Fin n) := by
  by_cases hne : Nonempty (Moving σ)
  · exact nonempty_orbit_equiv_of_continuum σ n hn
      (orbit_card_eq_continuum σ h_free (h_nonempty_continuum hne))
  · rw [not_nonempty_iff] at hne
    have horb : IsEmpty (Orbit σ) := ⟨fun o => hne.false (Quotient.out o)⟩
    exact ⟨Equiv.equivOfIsEmpty (Orbit σ) (Orbit σ × Fin n)⟩

lemma exists_perm_root_of_orbit_equiv (σ : Equiv.Perm Plec) (n : ℕ) (hn : Nat.succ 0 ≤ n)
    (h_free : ∀ (x : Moving σ) (k : ℤ), (σ ^ k) x.1 = x.1 → k = 0)
    {I : Type*} (e_orb : Orbit σ ≃ I × Fin n) :
    ∃ τ : Equiv.Perm Plec, τ ^ n = σ := by
  let e : Moving σ ≃ I × Fin n × ℤ :=
    (orbitEquiv σ h_free).trans ((Equiv.prodCongr e_orb (Equiv.refl ℤ)).trans (Equiv.prodAssoc I (Fin n) ℤ))
  let τM : Equiv.Perm (Moving σ) := Equiv.permCongr e.symm (rootPerm I n hn)
  let τ : Equiv.Perm Plec := Equiv.Perm.extendDomain τM (Equiv.refl (Moving σ))
  refine ⟨τ, ?_⟩
  refine Equiv.ext fun x => ?_
  rw [Equiv.Perm.coe_pow]
  by_cases hx : σ x ≠ x
  · have hpowM : ∀ t : ℕ, (τ^[t]) x = (τM^[t] ⟨x, hx⟩).1 := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
          exact Equiv.Perm.extendDomain_apply_subtype τM (Equiv.refl (Moving σ)) (τM^[t] ⟨x, hx⟩).2
    rw [hpowM n]
    have hτM_n : τM^[n] ⟨x, hx⟩ = (τM ^ n) ⟨x, hx⟩ := by
      rw [Equiv.Perm.coe_pow]
    rw [hτM_n]
    dsimp [τM]
    have hpow_congr : ∀ t : ℕ,
        (Equiv.permCongr e.symm (rootPerm I n hn)) ^ t =
          Equiv.permCongr e.symm ((rootPerm I n hn) ^ t) := by
      intro t
      induction t with
      | zero => ext y; simp
      | succ t ih =>
          rw [pow_succ', pow_succ', ih, ← Equiv.permCongr_mul]
    rw [hpow_congr n, Equiv.permCongr_apply, Equiv.symm_symm]
    rcases he : e ⟨x, hx⟩ with ⟨i, j, k⟩
    rw [rootPerm_pow_n]
    have hstep : e ⟨σ x, fun h => hx (σ.injective h)⟩ = ⟨i, j, k + 1⟩ := by
      dsimp [e] at he ⊢
      rw [orbitEquiv_apply_sigma σ h_free ⟨x, hx⟩]
      simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Equiv.prodAssoc_apply] at he ⊢
      injection he with h1 h2
      subst h1
      injection h2 with h2a h2b
      subst h2a h2b
      rfl
    rw [← hstep, Equiv.symm_apply_apply]
  · push Not at hx
    have hfix : ∀ t : ℕ, (τ^[t]) x = x := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
          rw [Function.iterate_succ_apply', ih]
          exact Equiv.Perm.extendDomain_apply_not_subtype τM (Equiv.refl (Moving σ)) (by simpa using hx)
    rw [hfix n, hx]

lemma build_g (n m : ℕ) (hn : n ≠ 0) :
    ∃ g : Plec → Plec, (nsmulP n) ∘ g = nsmulP m := by
  let e : Plec ≃ Plec := Equiv.ofBijective (nsmulP n) (nsmulP_bijective hn)
  refine ⟨e.symm ∘ nsmulP m, ?_⟩
  funext x
  change e (e.symm (nsmulP m x)) = nsmulP m x
  exact e.apply_symm_apply _

theorem exists_g (P : NNRat → (Plec → Plec) → Prop)
    (is_integer : ∀ (q : NNRat), q.den = 1 → P q (nsmulP q.num))
    (h_spec : ∀ (q : NNRat) (g : Plec → Plec),
      (nsmulP q.den) ∘ g = nsmulP q.num → P q g) :
    ∀ q : NNRat, ∃ g : Plec → Plec, P q g := by
  intro q
  by_cases h : q.den = 1
  · exact ⟨nsmulP q.num, is_integer q h⟩
  · obtain ⟨g, h_eq⟩ := build_g q.den q.num q.val.den_nz
    exact ⟨g, h_spec q g h_eq⟩

open Cardinal Topology

instance : PerfectSpace Plec := by
  refine ⟨?_⟩
  rw [preperfect_iff_nhds]
  intro x _ U hU
  rcases eq_single x.2 with ⟨i, s, hs, hx⟩
  have hx' : x = pt i s hs := Subtype.ext hx
  subst x
  rcases Metric.mem_nhds_iff.mp hU with ⟨ε, hε, hball⟩
  let t := s + ε / 2
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let y := pt i t ht
  have hdist : dist y (pt i s hs) ≤ ε / 2 := by
    rw [Subtype.dist_eq]
    change dist (Pi.single i t : V) (Pi.single i s : V) ≤ ε / 2
    apply (dist_pi_le_iff (by positivity : 0 ≤ ε / 2)).2
    intro j
    by_cases hji : j = i
    · subst j
      simp only [Pi.single_eq_same]
      rw [Real.dist_eq]
      dsimp [t]
      rw [abs_of_nonneg (by linarith)]
      linarith
    · simp [t, hji]
      positivity
  have hyball : y ∈ Metric.ball (pt i s hs) ε := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt hdist (by linarith)
  have hne : y ≠ pt i s hs := by
    intro h
    have hcoord : s + ε / 2 = s := by
      simpa [y, pt, t] using congrArg (fun z : Plec => z.1 i) h
    linarith
  exact ⟨y, ⟨hball hyball, Set.mem_univ _⟩, hne⟩

lemma moving_cardinal_eq_continuum
    (σ : Equiv.Perm Plec) (hcont : Continuous σ)
    (hne : Nonempty (Moving σ)) :
    Cardinal.mk (Moving σ) = Cardinal.continuum := by
  -- 1. `U := { x | σ x ≠ x }` is open
  have hopen : IsOpen { x : Plec | σ x ≠ x } := isOpen_ne_fun hcont continuous_id
  -- 2. Upper bound: `#(Moving σ) ≤ #Plec ≤ 𝔠`
  have hplec_le : Cardinal.mk Plec ≤ Cardinal.continuum := by
    let B := TopologicalSpace.countableBasis Plec
    have hB_count : B.Countable := TopologicalSpace.countable_countableBasis Plec
    have hinj : Function.Injective (fun x : Plec => ({ U : B | x ∈ (U : Set Plec) } : Set B)) := by
      intro x y hxy
      by_contra hne_xy
      have hbasis := TopologicalSpace.isBasis_countableBasis Plec
      rcases t2_separation hne_xy with ⟨V, W, hVopen, hWopen, hxV, hyW, hdisj⟩
      rcases hbasis.mem_nhds_iff.mp (hVopen.mem_nhds hxV) with ⟨U, hUB, hxU, hUV⟩
      have hmem : (⟨U, hUB⟩ : B) ∈ ({ U : B | x ∈ (U : Set Plec) } : Set B) := hxU
      dsimp only at hxy
      rw [hxy] at hmem
      exact Set.disjoint_left.mp hdisj (hUV hmem) hyW
    calc Cardinal.mk Plec
        ≤ Cardinal.mk (Set B) := Cardinal.mk_le_of_injective hinj
      _ = 2 ^ Cardinal.mk B := Cardinal.mk_set
      _ ≤ 2 ^ Cardinal.aleph0 := Cardinal.power_le_power_left (by norm_num) hB_count.le_aleph0
      _ = Cardinal.continuum := Cardinal.two_power_aleph0
  have hle : Cardinal.mk (Moving σ) ≤ Cardinal.continuum :=
    (Cardinal.mk_subtype_le _).trans hplec_le
    -- 3. Lower bound: `Moving σ` is open in `Plec`, hence `PolishSpace (Moving σ)`
  have hMovingPolish : PolishSpace (Moving σ) := hopen.polishSpace
  let eUp := upgradeIsCompletelyMetrizable (Moving σ)
  have hMovingPerfect : PerfectSpace (Moving σ) := by
    refine ⟨?_⟩
    rw [preperfect_iff_nhds]
    rintro ⟨x, hx⟩ - V hV
    rw [nhds_subtype_eq_comap, Filter.mem_comap] at hV
    rcases hV with ⟨W, hW, hWV⟩
    have hW' : W ∩ { y | σ y ≠ y } ∈ 𝓝 x := Filter.inter_mem hW (hopen.mem_nhds hx)
    have hxacc := PerfectSpace.univ_preperfect x (Set.mem_univ x)
    rw [accPt_iff_nhds] at hxacc
    rcases hxacc _ hW' with ⟨y, hy, hyx⟩
    have hy' : y ∈ W ∩ {y | σ y ≠ y} := by simpa using hy
    rcases hy' with ⟨hyW, hyM⟩
    exact ⟨⟨y, hyM⟩, ⟨hWV hyW, Set.mem_univ _⟩, fun h_eq => hyx (congr_arg Subtype.val h_eq)⟩
  have hMovingPerfectSet : Perfect (Set.univ : Set (Moving σ)) :=
    ⟨isClosed_univ, hMovingPerfect.univ_preperfect⟩
  obtain ⟨f, -, -, hf_inj⟩ :=
    @Perfect.exists_nat_bool_injection (Moving σ) eUp.toMetricSpace (Set.univ : Set (Moving σ))
      hMovingPerfectSet ⟨hne.some, Set.mem_univ _⟩ eUp.toCompleteSpace
  have hge : Cardinal.continuum ≤ Cardinal.mk (Moving σ) := by
    calc Cardinal.continuum
        = Cardinal.mk (ℕ → Bool) := by simp [Cardinal.mk_pi]
      _ ≤ Cardinal.mk (Moving σ) :=
          Cardinal.mk_le_of_injective hf_inj
  exact le_antisymm hle hge

theorem exists_nnqsmulP :
    ∀ q : NNRat, ∃ g : Plec → Plec, (nsmulP q.den) ∘ g = nsmulP q.num := by
  refine exists_g (fun q g => (nsmulP q.den) ∘ g = nsmulP q.num) ?_ ?_
  · intro q hden
    rw [hden]
    funext x
    change (1 : ℕ) • (q.num • x) = q.num • x
    rw [one_nsmulP]
  · intro q g hroot
    exact hroot

/-- Choose the map whose natural denominator scaling recovers the numerator scaling. -/
noncomputable def nnqsmulP (q : NNRat) (x : Plec) : Plec :=
  if _h : q.den = 1 then nsmulP q.num x else Classical.choose (exists_nnqsmulP q) x

theorem nnqsmulP_denominator_spec (q : NNRat) :
    (nsmulP q.den) ∘ (nnqsmulP q) = nsmulP q.num := by
  by_cases hden : q.den = 1
  · have hfun : nnqsmulP q = nsmulP q.num := by
      funext x
      simp [nnqsmulP, hden]
    rw [hfun, hden]
    funext x
    change (1 : ℕ) • (q.num • x) = q.num • x
    rw [one_nsmulP]
  · have hfun : nnqsmulP q = Classical.choose (exists_nnqsmulP q) := by
      funext x
      simp [nnqsmulP, hden]
    rw [hfun]
    exact Classical.choose_spec (exists_nnqsmulP q)

lemma nnrat_cast_mul_den (q : NNRat) :
    (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
  rw [NNRat.cast_def]
  simp [NNRat.num, NNRat.den]

noncomputable instance : SMul NNRat Plec := ⟨nnqsmulP⟩

@[simp] lemma nnqsmulP_smul (q : NNRat) (x : Plec) : q • x = nnqsmulP q x := rfl

/-- The chosen denominator-clearing map is the usual nonnegative rational scaling. -/
def nnqsmulPCoord (q : NNRat) (x : Plec) : Plec :=
  ⟨fun i => (q : ℝ) * x.1 i,
    ⟨fun i => mul_nonneg (by positivity) (x.2.1 i), fun i j hij => by
      rcases x.2.2 i j hij with hi | hj
      · left; simp [hi]
      · right; simp [hj]⟩⟩

lemma nnqsmulPCoord_pt (q : NNRat) (i : Fin 3) (s : ℝ) (hs : 0 ≤ s) :
    nnqsmulPCoord q (pt i s hs) = pt i ((q : ℝ) * s) (by positivity) := by
  apply Subtype.ext
  funext j
  simp [nnqsmulPCoord, pt, Pi.single_apply]

lemma nnqsmulPCoord_line {q : NNRat} {k : Fin 3} {x : Plec} (hx : x.1 k = 0) :
    (nnqsmulPCoord q x).1 k = 0 ∧
      φ k (nnqsmulPCoord q x).1 = (q : ℝ) * φ k x.1 := by
  refine ⟨by simp [nnqsmulPCoord, hx], ?_⟩
  simp [φ, nnqsmulPCoord]
  ring

lemma nnqsmulPCoord_den (q : NNRat) (x : Plec) :
    nsmulP q.den (nnqsmulPCoord q x) = nsmulP q.num x := by
  obtain ⟨i, s, hs, hx⟩ := eq_single x.2
  have hx' : x = pt i s hs := Subtype.ext hx
  subst x
  rw [nnqsmulPCoord_pt, nsmulP_pt, nsmulP_pt]
  apply Subtype.ext
  change (Pi.single i ((q.den : ℝ) * ((q : ℝ) * s)) : V) =
    (Pi.single i ((q.num : ℝ) * s) : V)
  have hscale : (q.den : ℝ) * ((q : ℝ) * s) = (q.num : ℝ) * s := by
    calc
      (q.den : ℝ) * ((q : ℝ) * s) = ((q : ℝ) * (q.den : ℝ)) * s := by ring
      _ = (q.num : ℝ) * s := by rw [nnrat_cast_mul_den]
  rw [hscale]

lemma nnqsmulP_eq_coord (q : NNRat) : nnqsmulP q = nnqsmulPCoord q := by
  funext x
  apply (nsmulP_bijective q.val.den_nz).1
  calc
    nsmulP q.den (nnqsmulP q x) = nsmulP q.num x := by
      exact congrFun (nnqsmulP_denominator_spec q) x
    _ = nsmulP q.den (nnqsmulPCoord q x) := (nnqsmulPCoord_den q x).symm

@[simp] lemma natural_number_reduction_nnqsmulP (x : Plec) (q : NNRat) (h : q.den == 1) :
    q • x = q.num • x := by
  have hden : q.den = 1 := beq_iff_eq.mp h
  change nnqsmulP q x = nsmulP q.num x
  simp [nnqsmulP, hden]

lemma zero_nnqsmulP (x : Plec) : (0 : NNRat) • x = 0 := by
  rw [natural_number_reduction_nnqsmulP x 0 rfl]
  exact zero_nsmulP x

lemma one_nnqsmulP (x : Plec) : (1 : NNRat) • x = x := by
  rw [natural_number_reduction_nnqsmulP x 1 rfl]
  exact one_nsmulP x

lemma nnqsmulPCoord_add (r : NNRat) (x y : Plec) :
    nnqsmulPCoord r (x + y) = nnqsmulPCoord r x + nnqsmulPCoord r y := by
  obtain ⟨k, hx, hy⟩ := exists_common_line x y
  obtain ⟨hxy, hφxy⟩ := line_add hx hy
  obtain ⟨h1, h1φ⟩ := nnqsmulPCoord_line hxy
  obtain ⟨h2, h2φ⟩ := nnqsmulPCoord_line hx
  obtain ⟨h3, h3φ⟩ := nnqsmulPCoord_line hy
  obtain ⟨h4, h4φ⟩ := line_add h2 h3
  exact Subtype.ext <| line_inj (nnqsmulPCoord r (x + y)).2
    (nnqsmulPCoord r x + nnqsmulPCoord r y).2 h1 h4
    (by rw [h1φ, h4φ, h2φ, h3φ, hφxy]; ring)

lemma nnqsmulP_add (r : NNRat) (x y : Plec) : r • (x + y) = r • x + r • y := by
  simpa only [nnqsmulP_smul, nnqsmulP_eq_coord] using nnqsmulPCoord_add r x y

lemma nnqsmulPCoord_add_scalar (r s : NNRat) (x : Plec) :
    nnqsmulPCoord (r + s) x = nnqsmulPCoord r x + nnqsmulPCoord s x := by
  obtain ⟨k, hx, -⟩ := exists_common_line x x
  obtain ⟨h1, h1φ⟩ := nnqsmulPCoord_line hx (q := r + s)
  obtain ⟨h2, h2φ⟩ := nnqsmulPCoord_line hx (q := r)
  obtain ⟨h3, h3φ⟩ := nnqsmulPCoord_line hx (q := s)
  obtain ⟨h4, h4φ⟩ := line_add h2 h3
  exact Subtype.ext <| line_inj (nnqsmulPCoord (r + s) x).2
    (nnqsmulPCoord r x + nnqsmulPCoord s x).2 h1 h4
    (by rw [h1φ, h4φ, h2φ, h3φ]; push_cast; ring)

lemma add_nnqsmulP (r s : NNRat) (x : Plec) : (r + s) • x = r • x + s • x := by
  simpa only [nnqsmulP_smul, nnqsmulP_eq_coord] using nnqsmulPCoord_add_scalar r s x

lemma nnqsmulPCoord_mul (r s : NNRat) (x : Plec) :
    nnqsmulPCoord (r * s) x = nnqsmulPCoord r (nnqsmulPCoord s x) := by
  apply Subtype.ext
  funext i
  simp [nnqsmulPCoord]
  ring

lemma mul_nnqsmulP (r s : NNRat) (x : Plec) : (r * s) • x = r • s • x := by
  simpa only [nnqsmulP_smul, nnqsmulP_eq_coord] using nnqsmulPCoord_mul r s x

lemma nnqsmulP_zero (q : NNRat) : q • (0 : Plec) = 0 := by
  conv_lhs =>
    arg 2
    rw [← zero_nnqsmulP (0 : Plec)]
  rw [←mul_nnqsmulP, mul_zero, zero_nnqsmulP]

noncomputable instance : SMul NNRatᵐᵒᵖ Plec := ⟨fun q x => nnqsmulP q.unop x⟩

@[simp] lemma op_nnqsmulP_eq (q : NNRat) (x : Plec) :
    MulOpposite.op q • x = q • x := rfl

@[simp] lemma left_right_nnqsmul_eq (q: NNRat) (x : Plec) : MulOpposite.op q • x = q • x := rfl

/-- **Pleccatives form a `NNRat`-semibimodule.** -/
instance : MagmaSemiBiModuleSingleSemiring NNRat Plec where
  left_smul_add := nnqsmulP_add
  add_left_smul := add_nnqsmulP
  mul_left_smul := mul_nnqsmulP
  one_left_smul := one_nnqsmulP
  zero_left_smul := zero_nnqsmulP
  left_smul_zero := nnqsmulP_zero
  right_smul_add x y r := by simp only [left_right_nnqsmul_eq]; exact nnqsmulP_add r x y
  add_right_smul x r s := by simp only [left_right_nnqsmul_eq]; exact add_nnqsmulP r s x
  mul_right_smul x r s := by simp only [left_right_nnqsmul_eq]; rw [mul_comm]; exact mul_nnqsmulP s r x
  one_right_smul x := by simp only [left_right_nnqsmul_eq]; exact one_nnqsmulP x
  zero_right_smul x := by simp only [left_right_nnqsmul_eq]; exact zero_nnqsmulP x
  right_smul_zero r := by simp only [left_right_nnqsmul_eq]; exact nnqsmulP_zero r
  smul_comm r s x := by
    simp only [left_right_nnqsmul_eq]; rw [← mul_nnqsmulP, ← mul_nnqsmulP, mul_comm]

/-! **Scaling by Reals** -/

open Filter

lemma approxNNRat_bounds (x : NNReal) (n : ℕ) :
    max 0 ((x : ℝ) - 1 / (n + 1 : ℝ)) < (x : ℝ) + 1 / (n + 1 : ℝ) := by
  have hpos : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
  have hx : (0 : ℝ) ≤ x := x.coe_nonneg
  exact max_lt (by linarith) (by linarith)

noncomputable def approxRatSeq (x : NNReal) (n : ℕ) : ℚ :=
  Classical.choose (exists_rat_btwn (approxNNRat_bounds x n))

lemma approxRatSeq_spec (x : NNReal) (n : ℕ) :
    max 0 ((x : ℝ) - 1 / (n + 1 : ℝ)) < (approxRatSeq x n : ℝ) ∧
      (approxRatSeq x n : ℝ) < (x : ℝ) + 1 / (n + 1 : ℝ) :=
  Classical.choose_spec (exists_rat_btwn (approxNNRat_bounds x n))

lemma rat_toNNRat_coe_real (q : ℚ) (hq : 0 ≤ q) :
    (q.toNNRat : ℝ) = (q : ℝ) := by
  rw [← Rat.cast_nnratCast]
  exact congrArg (fun z : ℚ => (z : ℝ)) (Rat.coe_toNNRat q hq)

noncomputable def approxNNRatSeq (x : NNReal) : ℕ → NNRat := fun n =>
  (approxRatSeq x n).toNNRat

noncomputable def nnrsmulP: NNReal → Plec → Plec
  | r, x => limUnder atTop
    (fun n => (nnqsmulP ∘ (approxNNRatSeq r)) n x)

    /-- Explicit coordinatewise `NNReal`-scaling on the tripod. -/
def nnrsmulPCoord (r : NNReal) (x : Plec) : Plec :=
  ⟨fun i => (r : ℝ) * x.1 i,
    ⟨fun i => mul_nonneg r.2 (x.2.1 i), fun i j hij => by
      rcases x.2.2 i j hij with hi | hj
      · left; simp [hi]
      · right; simp [hj]⟩⟩

lemma nnrsmulPCoord_line {r : NNReal} {k : Fin 3} {x : Plec} (hx : x.1 k = 0) :
    (nnrsmulPCoord r x).1 k = 0 ∧
      φ k (nnrsmulPCoord r x).1 = (r : ℝ) * φ k x.1 := by
  refine ⟨by simp [nnrsmulPCoord, hx], ?_⟩
  simp [φ, nnrsmulPCoord]
  ring

/-- If `q : ℕ → ℚ≥0` tends to `r : ℝ≥0`, then `nnqsmulP (q n) x` tends to `nnrsmulPCoord r x`. -/
theorem tendsto_nnqsmulP (r : NNReal) (x : Plec) {q : ℕ → NNRat}
    (hq : Tendsto (fun n => (q n : NNReal)) atTop (𝓝 r)) :
    Tendsto (fun n => nnqsmulP (q n) x) atTop (𝓝 (nnrsmulPCoord r x)) := by
  rw [tendsto_subtype_rng]
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hqR : Tendsto (fun n => ((q n : NNRat) : ℝ)) atTop (𝓝 (r : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hq
  simpa [nnqsmulP_eq_coord, nnqsmulPCoord, nnrsmulPCoord] using hqR.mul_const (x.1 i)

/-- Consequently, `nnrsmulP r x` equals `nnrsmulPCoord r x` whenever `approxNNRatSeq r`
converges to `r`. -/
theorem nnrsmulP_eq_coord (r : NNReal) (x : Plec)
    (happrox : Tendsto (fun n => (approxNNRatSeq r n : NNReal)) atTop (𝓝 r)) :
    nnrsmulP r x = nnrsmulPCoord r x :=
  (tendsto_nnqsmulP r x happrox).limUnder_eq

noncomputable instance : SMul NNReal Plec := ⟨nnrsmulP⟩

@[simp] lemma nnrsmulP_smul (r : NNReal) (x : Plec) : r • x = nnrsmulP r x := rfl

lemma tendsto_approxNNRatSeq (x : NNReal) :
    Tendsto (fun n => (approxNNRatSeq x n : NNReal)) atTop (𝓝 x) := by
  rw [← NNReal.tendsto_coe]
  have hε : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hconst : Tendsto (fun _ : ℕ => (x : ℝ)) atTop (𝓝 (x : ℝ)) := tendsto_const_nhds
  have hlower : Tendsto (fun n : ℕ => (x : ℝ) - 1 / (n + 1 : ℝ)) atTop (𝓝 (x : ℝ)) := by
    simpa using hconst.sub hε
  have hupper : Tendsto (fun n : ℕ => (x : ℝ) + 1 / (n + 1 : ℝ)) atTop (𝓝 (x : ℝ)) := by
    simpa using hconst.add hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ?_)
  · have hq0 : 0 ≤ approxRatSeq x n := by
      have hq0R : (0 : ℝ) ≤ (approxRatSeq x n : ℝ) :=
        (le_max_left _ _).trans (approxRatSeq_spec x n).1.le
      exact_mod_cast hq0R
    change (x : ℝ) - 1 / (n + 1 : ℝ) ≤ (approxNNRatSeq x n : ℝ)
    dsimp only [approxNNRatSeq]
    rw [rat_toNNRat_coe_real _ hq0]
    exact (le_max_right (0 : ℝ) ((x : ℝ) - 1 / (n + 1 : ℝ))).trans
      (approxRatSeq_spec x n).1.le
  · have hq0 : 0 ≤ approxRatSeq x n := by
      have hq0R : (0 : ℝ) ≤ (approxRatSeq x n : ℝ) :=
        (le_max_left _ _).trans (approxRatSeq_spec x n).1.le
      exact_mod_cast hq0R
    change (approxNNRatSeq x n : ℝ) ≤ (x : ℝ) + 1 / (n + 1 : ℝ)
    dsimp only [approxNNRatSeq]
    rw [rat_toNNRat_coe_real _ hq0]
    exact (approxRatSeq_spec x n).2.le

lemma nnrsmulP_eq_coord' (r : NNReal) (x : Plec) :
    nnrsmulP r x = nnrsmulPCoord r x :=
  nnrsmulP_eq_coord r x (tendsto_approxNNRatSeq r)

lemma zero_nnrsmulP (x : Plec) : (0 : NNReal) • x = 0 := by
  rw [nnrsmulP_smul, nnrsmulP_eq_coord']
  apply Subtype.ext
  funext i
  simp [nnrsmulPCoord]

lemma one_nnrsmulP (x : Plec) : (1 : NNReal) • x = x := by
  rw [nnrsmulP_smul, nnrsmulP_eq_coord']
  apply Subtype.ext
  funext i
  simp [nnrsmulPCoord]

lemma nnrsmulPCoord_add (r : NNReal) (x y : Plec) :
    nnrsmulPCoord r (x + y) = nnrsmulPCoord r x + nnrsmulPCoord r y := by
  obtain ⟨k, hx, hy⟩ := exists_common_line x y
  obtain ⟨hxy, hφxy⟩ := line_add hx hy
  obtain ⟨h1, h1φ⟩ := nnrsmulPCoord_line hxy
  obtain ⟨h2, h2φ⟩ := nnrsmulPCoord_line hx
  obtain ⟨h3, h3φ⟩ := nnrsmulPCoord_line hy
  obtain ⟨h4, h4φ⟩ := line_add h2 h3
  exact Subtype.ext <| line_inj (nnrsmulPCoord r (x + y)).2
    (nnrsmulPCoord r x + nnrsmulPCoord r y).2 h1 h4
    (by rw [h1φ, h4φ, h2φ, h3φ, hφxy]; ring)

lemma nnrsmulP_add (r : NNReal) (x y : Plec) : r • (x + y) = r • x + r • y := by
  simpa only [nnrsmulP_smul, nnrsmulP_eq_coord'] using nnrsmulPCoord_add r x y

lemma nnrsmulPCoord_add_scalar (r' s : NNReal) (x : Plec) :
    nnrsmulPCoord (r' + s) x = nnrsmulPCoord r' x + nnrsmulPCoord s x := by
  obtain ⟨k, hx, -⟩ := exists_common_line x x
  obtain ⟨h1, h1φ⟩ := nnrsmulPCoord_line hx (r := r' + s)
  obtain ⟨h2, h2φ⟩ := nnrsmulPCoord_line hx (r := r')
  obtain ⟨h3, h3φ⟩ := nnrsmulPCoord_line hx (r := s)
  obtain ⟨h4, h4φ⟩ := line_add h2 h3
  exact Subtype.ext <| line_inj (nnrsmulPCoord (r' + s) x).2
    (nnrsmulPCoord r' x + nnrsmulPCoord s x).2 h1 h4
    (by rw [h1φ, h4φ, h2φ, h3φ]; push_cast; ring)

lemma add_nnrsmulP (r s : NNReal) (x : Plec) : (r + s) • x = r • x + s • x := by
  simpa only [nnrsmulP_smul, nnrsmulP_eq_coord'] using nnrsmulPCoord_add_scalar r s x

lemma nnrsmulPCoord_mul (r s : NNReal) (x : Plec) :
    nnrsmulPCoord (r * s) x = nnrsmulPCoord r (nnrsmulPCoord s x) := by
  apply Subtype.ext
  funext i
  simp [nnrsmulPCoord]
  ring

lemma mul_nnrsmulP (r s : NNReal) (x : Plec) : (r * s) • x = r • s • x := by
  simpa only [nnrsmulP_smul, nnrsmulP_eq_coord'] using nnrsmulPCoord_mul r s x

lemma nnrsmulP_zero (q : NNReal) : q • (0 : Plec) = 0 := by
  conv_lhs =>
    arg 2
    rw [← zero_nnrsmulP (0 : Plec)]
  rw [←mul_nnrsmulP, mul_zero, zero_nnrsmulP]

noncomputable instance : SMul NNRealᵐᵒᵖ Plec := ⟨fun r x => nnrsmulP r.unop x⟩

@[simp] lemma op_nnrsmulP_eq (r : NNReal) (x : Plec) :
    MulOpposite.op r • x = r • x := rfl

@[simp] lemma left_right_nnrsmul_eq (r: NNReal) (x : Plec) : MulOpposite.op r • x = r • x := rfl

/-- **Pleccatives form a `NNReal`-semibimodule.** -/
instance : MagmaSemiBiModuleSingleSemiring NNReal Plec where
  left_smul_add := nnrsmulP_add
  add_left_smul := add_nnrsmulP
  mul_left_smul := mul_nnrsmulP
  one_left_smul := one_nnrsmulP
  zero_left_smul := zero_nnrsmulP
  left_smul_zero := nnrsmulP_zero
  right_smul_add x y r := by simp only [left_right_nnrsmul_eq]; exact nnrsmulP_add r x y
  add_right_smul x r s := by simp only [left_right_nnrsmul_eq]; exact add_nnrsmulP r s x
  mul_right_smul x r s := by simp only [left_right_nnrsmul_eq]; rw [mul_comm]; exact mul_nnrsmulP s r x
  one_right_smul x := by simp only [left_right_nnrsmul_eq]; exact one_nnrsmulP x
  zero_right_smul x := by simp only [left_right_nnrsmul_eq]; exact zero_nnrsmulP x
  right_smul_zero r := by simp only [left_right_nnrsmul_eq]; exact nnrsmulP_zero r
  smul_comm r s x := by
    simp only [left_right_nnrsmul_eq]; rw [← mul_nnrsmulP, ← mul_nnrsmulP, mul_comm]

end Pleccative
