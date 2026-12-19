module

public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Topology.Order.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Cardinal.Basic

public import RanMagma.Framework

/-!
# The `N`-pod: `N` rays glued at `0`

For a finite type `ι` of *arms* with at least two elements, the `N`-pod (`N = #ι`) is the
union of the nonnegative coordinate half-axes of `ℝ^ι`, with the sup metric. `Pi.single i s`
is the point at distance `s` along arm `i`.

Addition is `x + y = ρ (x + y)`, where `ρ : ℝ^ι → NPod ι` subtracts the second-largest
coordinate and takes positive parts. On points: on one arm, add as usual; on two different
arms, the larger magnitude wins and keeps the difference.

Pleccatives are the case `ι = Fin 3` (see `Pleccative.lean`); `ι` with two elements gives
`(ℝ, +)`.

## Main results

* `ranInvertibleAddMagma : RanInvertibleAddMagma (NPod ι)`: the `N`-pod is an example of the
  framework (Polish, ANR via Tietze, continuous unital addition, Ran-continuous inverses).
* `pt_add_pt_self`: every nonzero number has `N - 1` opposites, one on each other arm.
* `lipschitz_ιP`: the inverse map is 1-Lipschitz for the Hausdorff metric.
* `line_add`, `assoc_on_line`: on each of the `N(N-1)/2` lines through `0` (pairs of arms)
  the addition is ordinary addition.
* `diassociative`, `left_alternative`, `right_alternative`, `flexible`, `power_associative`.
* `not_associative_of_three`, `not_moufang₁` … `not_moufang₄`, `not_add_right_injective`:
  failures, for any three distinct arms.
* `associative_iff_card_eq_two`: the addition is associative iff there are exactly two arms.
* `MagmaSemiBiModuleSingleSemiring R (NPod ι)` for `R = ℕ`, `ℚ≥0`, `ℝ≥0`.
-/

@[expose] public section

open Set Topology TopologicalSpace Metric

namespace NPod

open RanMagma

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

noncomputable section

/-- Ambient space `ℝ^ι` with the sup metric. -/
abbrev V (ι : Type) := ι → ℝ

/-- The `N`-pod: the nonnegative coordinate half-axes of `ℝ^ι`. -/
def npod (ι : Type) : Set (V ι) :=
  {v | (∀ i, 0 ≤ v i) ∧ ∀ i j, i ≠ j → v i = 0 ∨ v j = 0}

omit [DecidableEq ι] in
lemma offDiag_nonempty : (Finset.univ : Finset ι).offDiag.Nonempty := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact ⟨(i, j), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩⟩

/-- The second-largest coordinate (the largest minimum over pairs of distinct arms). -/
def sec (v : V ι) : ℝ :=
  (Finset.univ : Finset ι).offDiag.sup' offDiag_nonempty fun p => min (v p.1) (v p.2)

/-- Retraction `ℝ^ι → N-pod`: subtract the second-largest coordinate, take positive parts. -/
def ρ (v : V ι) : V ι := fun i => max (v i - sec v) 0

omit [DecidableEq ι] in
lemma min_le_sec (v : V ι) {i j : ι} (h : i ≠ j) : min (v i) (v j) ≤ sec v := by
  have hm : (i, j) ∈ (Finset.univ : Finset ι).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, h⟩
  exact Finset.le_sup' (fun p : ι × ι => min (v p.1) (v p.2)) hm

omit [DecidableEq ι] in
lemma pair_le_sec (v : V ι) {i j : ι} (h : i ≠ j) : v i ≤ sec v ∨ v j ≤ sec v :=
  min_le_iff.mp (min_le_sec v h)

omit [DecidableEq ι] in
lemma ρ_mem (v : V ι) : ρ v ∈ npod ι := by
  refine ⟨fun i => le_max_right _ _, fun i j h => ?_⟩
  rcases pair_le_sec v h with h' | h'
  · left; exact max_eq_right (by linarith)
  · right; exact max_eq_right (by linarith)

omit [DecidableEq ι] in
lemma sec_of_mem {v : V ι} (hv : v ∈ npod ι) : sec v = 0 := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun p hp => ?_
    rcases hv.2 p.1 p.2 (Finset.mem_offDiag.mp hp).2.2 with h | h
    · rw [h]; exact min_le_left _ _
    · rw [h]; exact min_le_right _ _
  · obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    exact (le_min (hv.1 i) (hv.1 j)).trans (min_le_sec v hij)

omit [DecidableEq ι] in
lemma ρ_of_mem {v : V ι} (hv : v ∈ npod ι) : ρ v = v := by
  funext i
  simp [ρ, sec_of_mem hv, hv.1 i]

omit [DecidableEq ι] in
lemma continuous_sec : Continuous (sec : V ι → ℝ) := by
  unfold sec
  exact Continuous.finset_sup'_apply _ fun p _ =>
    (continuous_apply p.1).min (continuous_apply p.2)

omit [DecidableEq ι] in
lemma continuous_ρ : Continuous (ρ : V ι → V ι) :=
  continuous_pi fun i => ((continuous_apply i).sub continuous_sec).max continuous_const

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
lemma isClosed_npod : IsClosed (npod ι) := by
  have h1 : IsClosed {v : V ι | ∀ i, 0 ≤ v i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h2 : IsClosed {v : V ι | ∀ i j, i ≠ j → v i = 0 ∨ v j = 0} := by
    simp only [Set.ofPred_forall, Set.ofPred_or]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply j) continuous_const)
  exact h1.inter h2

end

end NPod

/-- The `N`-pod as a type. -/
abbrev NPod (ι : Type) := ↥(NPod.npod ι)

namespace NPod

open RanMagma

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

noncomputable section

instance : Zero (NPod ι) := ⟨⟨0, fun _ => le_rfl, fun _ _ _ => Or.inl rfl⟩⟩

/-- `N`-pod addition: retract the vector sum onto the `N`-pod. -/
instance : Add (NPod ι) := ⟨fun x y => ⟨ρ (x.1 + y.1), ρ_mem _⟩⟩

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
@[simp] lemma coe_zero : ((0 : NPod ι) : V ι) = 0 := rfl
omit [DecidableEq ι] in
@[simp] lemma coe_add (x y : NPod ι) : ((x + y : NPod ι) : V ι) = ρ (x.1 + y.1) := rfl

instance : AddZeroClass (NPod ι) where
  zero_add x := Subtype.ext (by simp [ρ_of_mem x.2])
  add_zero x := Subtype.ext (by simp [ρ_of_mem x.2])

omit [DecidableEq ι] in
theorem add_comm' (x y : NPod ι) : x + y = y + x := Subtype.ext (by simp [add_comm])

omit [DecidableEq ι] in
theorem continuous_add' : Continuous fun p : NPod ι × NPod ι => p.1 + p.2 :=
  (continuous_ρ.comp ((continuous_subtypeVal.comp continuous_fst).add
    (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

instance : PolishSpace (NPod ι) := isClosed_npod.polishSpace

instance : TietzeExtension.{0, 0} (NPod ι) :=
  TietzeExtension.of_retract (Z := V ι) ⟨Subtype.val, continuous_subtypeVal⟩
    ⟨fun v => ⟨ρ v, ρ_mem v⟩, continuous_ρ.subtype_mk _⟩
    (by ext x : 2; simp [ρ_of_mem x.2])

omit [DecidableEq ι] in
theorem isANR : IsANR (NPod ι) := isANR_of_tietze (NPod ι)

/-! ### Points of the `N`-pod -/

omit [Fintype ι] [Nontrivial ι] in
lemma single_mem (j : ι) {s : ℝ} (hs : 0 ≤ s) : (Pi.single j s : V ι) ∈ npod ι := by
  refine ⟨fun i => ?_, fun i k hik => ?_⟩
  · by_cases h : i = j
    · subst h; simp [hs]
    · simp [h]
  · by_cases h : i = j
    · subst h; right; simp [Ne.symm hik]
    · left; simp [h]

lemma eq_single {v : V ι} (hv : v ∈ npod ι) : ∃ i s, 0 ≤ s ∧ v = Pi.single i s := by
  by_cases h : ∃ i, v i ≠ 0
  · obtain ⟨i, hi⟩ := h
    refine ⟨i, v i, hv.1 i, funext fun l => ?_⟩
    by_cases hl : l = i
    · subst hl; simp
    · rw [Pi.single_eq_of_ne hl]
      exact (hv.2 i l (Ne.symm hl)).resolve_left hi
  · push Not at h
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact ⟨i, 0, le_rfl, funext fun l => by simp [h l]⟩

/-- Magnitude of an `N`-pod point. -/
def σ (v : V ι) : ℝ := ∑ i, v i

omit [Nontrivial ι] in
@[simp] lemma σ_single (i : ι) (s : ℝ) : σ (Pi.single i s : V ι) = s := by
  simp [σ]

omit [DecidableEq ι] [Nontrivial ι] in
lemma σ_nonneg {v : V ι} (hv : v ∈ npod ι) : 0 ≤ σ v :=
  Finset.sum_nonneg fun i _ => hv.1 i

/-- The point at distance `s` along arm `j`. -/
def pt (j : ι) (s : ℝ) (hs : 0 ≤ s) : NPod ι := ⟨Pi.single j s, single_mem j hs⟩

omit [Fintype ι] [Nontrivial ι] in
@[simp] lemma coe_pt (j : ι) (s : ℝ) (hs : 0 ≤ s) : (pt j s hs : V ι) = Pi.single j s := rfl

omit [Fintype ι] [Nontrivial ι] in
lemma pt_zero (j : ι) : pt j 0 le_rfl = 0 := Subtype.ext (by simp)

lemma eq_pt (x : NPod ι) : ∃ i s, ∃ hs : 0 ≤ s, x = pt i s hs := by
  obtain ⟨i, s, hs, h⟩ := eq_single x.2
  exact ⟨i, s, hs, Subtype.ext h⟩

/-! ### Lines through `0` -/

/-- `v` is supported on arms `i` and `j`. -/
def OnLine (i j : ι) (v : V ι) : Prop := ∀ l, l ≠ i → l ≠ j → v l = 0

/-- Coordinate on the line through arms `i` and `j`. -/
def φ (i j : ι) (v : V ι) : ℝ := v i - v j

omit [Fintype ι] [Nontrivial ι] in
lemma single_onLine_left (i j : ι) (s : ℝ) : OnLine i j (Pi.single i s : V ι) :=
  fun l hl _ => by simp [hl]

omit [Fintype ι] [Nontrivial ι] in
lemma single_onLine_right (i j : ι) (s : ℝ) : OnLine i j (Pi.single j s : V ι) :=
  fun l _ hl => by simp [hl]

lemma sec_onLine {u : V ι} {i j : ι} (hij : i ≠ j) (hu : OnLine i j u) (ha : 0 ≤ u i)
    (hb : 0 ≤ u j) : sec u = min (u i) (u j) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun p hp => ?_
    obtain ⟨-, -, hne⟩ := Finset.mem_offDiag.mp hp
    by_cases h1 : p.1 = i
    · by_cases h2 : p.2 = j
      · rw [h1, h2]
      · by_cases h2' : p.2 = i
        · exact absurd (h1.trans h2'.symm) hne
        · rw [hu p.2 h2' h2]; exact (min_le_right _ _).trans (le_min ha hb)
    · by_cases h1' : p.1 = j
      · by_cases h2 : p.2 = i
        · rw [h1', h2, min_comm]
        · by_cases h2' : p.2 = j
          · exact absurd (h1'.trans h2'.symm) hne
          · rw [hu p.2 h2 h2']; exact (min_le_right _ _).trans (le_min ha hb)
      · rw [hu p.1 h1 h1']; exact (min_le_left _ _).trans (le_min ha hb)
  · exact min_le_sec u hij

/-- On the line through arms `i ≠ j` the sum stays on the line, and the line coordinate is
additive: the addition is ordinary addition there. -/
theorem line_add {i j : ι} (hij : i ≠ j) {x y : NPod ι} (hx : OnLine i j x.1)
    (hy : OnLine i j y.1) :
    OnLine i j (x + y).1 ∧ φ i j (x + y).1 = φ i j x.1 + φ i j y.1 := by
  set u : V ι := x.1 + y.1 with hu
  have hul : OnLine i j u := fun l h1 h2 => by simp [hu, hx l h1 h2, hy l h1 h2]
  have ha : 0 ≤ u i := add_nonneg (x.2.1 _) (y.2.1 _)
  have hb : 0 ≤ u j := add_nonneg (x.2.1 _) (y.2.1 _)
  have hm := sec_onLine hij hul ha hb
  have hm0 : 0 ≤ sec u := hm ▸ le_min ha hb
  have hma : sec u ≤ u i := hm ▸ min_le_left _ _
  have hmb : sec u ≤ u j := hm ▸ min_le_right _ _
  refine ⟨fun l h1 h2 => ?_, ?_⟩
  · show max (u l - sec u) 0 = 0
    rw [hul l h1 h2]; exact max_eq_right (by linarith)
  · show max (u i - sec u) 0 - max (u j - sec u) 0 = φ i j x.1 + φ i j y.1
    rw [max_eq_left (by linarith), max_eq_left (by linarith)]
    simp only [φ, hu, Pi.add_apply]; ring

omit [Fintype ι] [Nontrivial ι] in
/-- `φ i j` is injective on the line through arms `i ≠ j`. -/
theorem line_inj {i j : ι} (hij : i ≠ j) {v w : V ι} (hv : v ∈ npod ι) (hw : w ∈ npod ι)
    (hvl : OnLine i j v) (hwl : OnLine i j w) (h : φ i j v = φ i j w) : v = w := by
  have hv1 := hv.1 i; have hv2 := hv.1 j
  have hw1 := hw.1 i; have hw2 := hw.1 j
  simp only [φ] at h
  funext l
  by_cases h1 : l = i
  · subst h1
    rcases hv.2 _ _ hij with a | a <;> rcases hw.2 _ _ hij with b | b <;> linarith
  · by_cases h2 : l = j
    · subst h2
      rcases hv.2 _ _ hij with a | a <;> rcases hw.2 _ _ hij with b | b <;> linarith
    · rw [hvl l h1 h2, hwl l h1 h2]

/-- The addition is associative on each line through `0`. -/
theorem assoc_on_line {i j : ι} (hij : i ≠ j) {a b c : NPod ι} (ha : OnLine i j a.1)
    (hb : OnLine i j b.1) (hc : OnLine i j c.1) : a + b + c = a + (b + c) := by
  obtain ⟨hab, hφab⟩ := line_add hij ha hb
  obtain ⟨hbc, hφbc⟩ := line_add hij hb hc
  obtain ⟨habc, hφabc⟩ := line_add hij hab hc
  obtain ⟨habc', hφabc'⟩ := line_add hij ha hbc
  exact Subtype.ext <| line_inj hij (a + b + c).2 (a + (b + c)).2 habc habc'
    (by rw [hφabc, hφabc', hφab, hφbc]; ring)

/-- Any two points lie on a common line through `0`. -/
theorem exists_common_line (x y : NPod ι) :
    ∃ i j, i ≠ j ∧ OnLine i j x.1 ∧ OnLine i j y.1 := by
  obtain ⟨a, s, -, hx⟩ := eq_single x.2
  obtain ⟨b, t, -, hy⟩ := eq_single y.2
  rw [hx, hy]
  by_cases hab : a = b
  · subst hab
    obtain ⟨c, hc⟩ := exists_ne a
    exact ⟨a, c, Ne.symm hc, single_onLine_left _ _ _, single_onLine_left _ _ _⟩
  · exact ⟨a, b, hab, single_onLine_left _ _ _, single_onLine_right _ _ _⟩

/-- Same arm: ordinary addition. -/
theorem pt_add_pt_same (i : ι) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    pt i s hs + pt i t ht = pt i (s + t) (add_nonneg hs ht) := by
  obtain ⟨c, hc⟩ := exists_ne i
  have h := line_add (Ne.symm hc) (x := pt i s hs) (y := pt i t ht)
    (single_onLine_left i c s) (single_onLine_left i c t)
  exact Subtype.ext <| line_inj (Ne.symm hc) (pt i s hs + pt i t ht).2 (pt i (s + t) _).2 h.1
    (single_onLine_left i c _) (by
      rw [h.2]; simp [φ, hc])

/-- Different arms: the larger magnitude wins and keeps the difference. -/
theorem pt_add_pt_of_le {i j : ι} (hij : i ≠ j) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hts : t ≤ s) : pt i s hs + pt j t ht = pt i (s - t) (by linarith) := by
  have h := line_add hij (x := pt i s hs) (y := pt j t ht)
    (single_onLine_left i j s) (single_onLine_right i j t)
  exact Subtype.ext <| line_inj hij (pt i s hs + pt j t ht).2 (pt i (s - t) _).2 h.1
    (single_onLine_left i j _) (by
      rw [h.2]; simp [φ, hij, Ne.symm hij]; ring)

/-- Two points at the same distance on different arms are opposites. -/
theorem pt_add_pt_self {i j : ι} (hij : i ≠ j) {s : ℝ} (hs : 0 ≤ s) :
    pt i s hs + pt j s hs = 0 := by
  rw [pt_add_pt_of_le hij hs hs le_rfl]
  exact Subtype.ext (by simp)

/-! ### Ran inverses -/

/-- The chosen inverses of `x`: its counterparts on the arms where `x` vanishes. -/
def invSet (x : NPod ι) : Set (NPod ι) :=
  (fun j => pt j (σ x.1) (σ_nonneg x.2)) '' {j | x.1 j = 0}

omit [Nontrivial ι] in
lemma invSet_finite (x : NPod ι) : (invSet x).Finite := (Set.toFinite _).image _

lemma invSet_nonempty (x : NPod ι) : (invSet x).Nonempty := by
  obtain ⟨a, s, -, hx⟩ := eq_single x.2
  obtain ⟨j, hj⟩ := exists_ne a
  exact ⟨_, j, by simp [hx, hj], rfl⟩

omit [Nontrivial ι] in
lemma invSet_ncard (x : NPod ι) : (invSet x).ncard ≤ Fintype.card ι :=
  (Set.ncard_image_le (Set.toFinite _)).trans ((Set.ncard_le_card _).trans (by simp))

/-- The inverse map as a map into nonempty compact sets. -/
def ιP (x : NPod ι) : NonemptyCompacts (NPod ι) :=
  ⟨⟨invSet x, (invSet_finite x).isCompact⟩, invSet_nonempty x⟩

@[simp] lemma coe_ιP (x : NPod ι) : (ιP x : Set (NPod ι)) = invSet x := rfl

theorem add_mem_invSet (x : NPod ι) : ∀ y ∈ invSet x, x + y = 0 := by
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨i, s, hs, rfl⟩ := eq_pt x
  simp only [Set.mem_ofPred_eq, coe_pt] at hj
  dsimp only
  have e : pt j (σ (pt i s hs).1) (σ_nonneg (pt i s hs).2) = pt j s hs :=
    Subtype.ext (by simp)
  rw [e]
  by_cases hij : i = j
  · subst hij
    have hs0 : s = 0 := by simpa using hj
    subst hs0
    have h0 : pt i 0 hs = 0 := Subtype.ext (by simp)
    rw [h0, add_zero]
  · exact pt_add_pt_self hij hs

omit [DecidableEq ι] [Nontrivial ι] in
/-- Coordinate bounds hidden in the sup distance. -/
lemma coord_le_dist (v w : V ι) (m : ι) : |v m - w m| ≤ dist v w := by
  simpa [Real.dist_eq] using dist_le_pi_dist v w m

omit [Nontrivial ι] in
/-- `dist (s eⱼ) (t eⱼ) ≤ |s - t|`. -/
lemma dist_single_same_le (j : ι) (s t : ℝ) :
    dist (Pi.single j s : V ι) (Pi.single j t) ≤ |s - t| := by
  refine (dist_pi_le_iff (abs_nonneg _)).2 fun m => ?_
  by_cases hm : m = j
  · subst hm; simp [Real.dist_eq]
  · simp [hm]

omit [Nontrivial ι] in
/-- `dist (s eⱼ) (t eₗ) ≤ max s t` for `s, t ≥ 0`. -/
lemma dist_single_le_max (j l : ι) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (Pi.single j s : V ι) (Pi.single l t) ≤ max s t := by
  refine (dist_pi_le_iff (le_max_of_le_left hs)).2 fun m => ?_
  rw [Real.dist_eq, abs_le]
  have h1 : (Pi.single j s : V ι) m = 0 ∨ (Pi.single j s : V ι) m = s := by
    by_cases hm : m = j
    · subst hm; simp
    · simp [hm]
  have h2 : (Pi.single l t : V ι) m = 0 ∨ (Pi.single l t : V ι) m = t := by
    by_cases hm : m = l
    · subst hm; simp
    · simp [hm]
  have := le_max_left s t; have := le_max_right s t
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;>
    constructor <;> linarith

/-- Every chosen inverse of `x` is within `dist x y` of a chosen inverse of `y`. -/
lemma invSet_close (x y : NPod ι) : ∀ a ∈ invSet x, ∃ b ∈ invSet y, dist a b ≤ dist x y := by
  rintro _ ⟨j, hj, rfl⟩
  obtain ⟨i, s, hs, rfl⟩ := eq_pt x
  obtain ⟨k, t, ht, rfl⟩ := eq_pt y
  simp only [Set.mem_ofPred_eq, coe_pt] at hj
  set D := dist (pt i s hs) (pt k t ht) with hDdef
  have hD : ∀ m, |(Pi.single i s : V ι) m - (Pi.single k t : V ι) m| ≤ D := fun m => by
    rw [hDdef, Subtype.dist_eq]; exact coord_le_dist _ _ m
  by_cases hyj : (Pi.single k t : V ι) j = 0
  · refine ⟨_, ⟨j, hyj, rfl⟩, ?_⟩
    rw [Subtype.dist_eq]
    simp only [coe_pt, σ_single]
    refine (dist_single_same_le j s t).trans ?_
    by_cases hik : i = k
    · subst hik; simpa using hD i
    · have h1 := hD i; have h2 := hD k
      simp [hik, Ne.symm hik, abs_of_nonneg hs, abs_of_nonneg ht] at h1 h2
      rw [abs_le]; constructor <;> linarith
  · have hkj : k = j := by
      by_contra h; exact hyj (by simp [Ne.symm h])
    subst hkj
    obtain ⟨l, hl⟩ := exists_ne k
    have hyl : (Pi.single k t : V ι) l = 0 := by simp [hl]
    refine ⟨_, ⟨l, hyl, rfl⟩, ?_⟩
    rw [Subtype.dist_eq]
    simp only [coe_pt, σ_single]
    refine (dist_single_le_max k l hs ht).trans (max_le ?_ ?_)
    · by_cases hs0 : s = 0
      · rw [hs0]; exact dist_nonneg
      · have hik : i ≠ k := by
          rintro rfl; exact hs0 (by simpa using hj)
        simpa [hik, abs_of_nonneg hs] using hD i
    · simpa [abs_of_nonneg ht, hj] using hD k

/-- The inverse map is 1-Lipschitz for the Hausdorff metric. -/
theorem lipschitz_ιP : LipschitzWith 1 (ιP : NPod ι → _) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [TopologicalSpace.NonemptyCompacts.dist_eq, NNReal.coe_one, one_mul]
  exact hausdorffDist_le_of_mem_dist dist_nonneg (invSet_close x y)
    (fun b hb => by
      obtain ⟨a, ha, h⟩ := invSet_close y x b hb
      exact ⟨a, ha, by rwa [dist_comm y x] at h⟩)

theorem ranContinuous_ιP : IsRanContinuous (ιP : NPod ι → _) :=
  .of_bounded (Fintype.card ι) invSet_finite invSet_ncard lipschitz_ιP.continuous

/-- **The `N`-pod** is a Polish ANR unital magma with Ran-continuous two-sided inverses. -/
def ranInvertibleAddMagma : RanInvertibleAddMagma (NPod ι) where
  isMagma := ⟨inferInstance, isANR, continuous_add'⟩
  ιL := ιP
  ιR := ιP
  ranL := ranContinuous_ιP
  ranR := ranContinuous_ιP
  right_inv := add_mem_invSet
  left_inv x y hy := by rw [add_comm']; exact add_mem_invSet x y hy

/-! ### Diassociativity -/

/-- The submagma generated by two elements. -/
inductive Gen (x y : NPod ι) : NPod ι → Prop
  | left : Gen x y x
  | right : Gen x y y
  | add {a b : NPod ι} : Gen x y a → Gen x y b → Gen x y (a + b)

lemma Gen.onLine {x y : NPod ι} {i j : ι} (hij : i ≠ j) (hx : OnLine i j x.1)
    (hy : OnLine i j y.1) {z : NPod ι} (hz : Gen x y z) : OnLine i j z.1 := by
  induction hz with
  | left => exact hx
  | right => exact hy
  | add _ _ iha ihb => exact (line_add hij iha ihb).1

/-- **Diassociativity**: the submagma generated by any two points is associative. -/
theorem diassociative (x y : NPod ι) {a b c : NPod ι} (ha : Gen x y a) (hb : Gen x y b)
    (hc : Gen x y c) : a + b + c = a + (b + c) := by
  obtain ⟨i, j, hij, hx, hy⟩ := exists_common_line x y
  exact assoc_on_line hij (ha.onLine hij hx hy) (hb.onLine hij hx hy) (hc.onLine hij hx hy)

theorem left_alternative (x y : NPod ι) : x + x + y = x + (x + y) :=
  diassociative x y .left .left .right

theorem right_alternative (x y : NPod ι) : y + x + x = y + (x + x) :=
  diassociative x y .right .left .left

theorem flexible (x y : NPod ι) : x + y + x = x + (y + x) :=
  diassociative x y .left .right .left

/-- Power associativity: every bracketing of sums of copies of `x` agrees. -/
theorem power_associative (x : NPod ι) {a b c : NPod ι} (ha : Gen x x a) (hb : Gen x x b)
    (hc : Gen x x c) : a + b + c = a + (b + c) :=
  diassociative x x ha hb hc

/-! ### Failures, for three distinct arms -/

omit [Fintype ι] [Nontrivial ι] in
lemma pt_congr (j : ι) {s t : ℝ} (h : s = t) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    pt j s hs = pt j t ht := by subst h; rfl

omit [Fintype ι] [Nontrivial ι] in
lemma pt_ne_pt {i j : ι} (hij : i ≠ j) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hs0 : s ≠ 0) :
    pt i s hs ≠ pt j t ht := by
  intro h
  have := congrArg (fun z : NPod ι => z.1 i) h
  simp [hij] at this
  exact hs0 this

omit [Fintype ι] [Nontrivial ι] in
lemma pt_ne_zero (i : ι) {s : ℝ} (hs : 0 ≤ s) (hs0 : s ≠ 0) : pt i s hs ≠ 0 := by
  intro h
  have := congrArg (fun z : NPod ι => z.1 i) h
  simp at this
  exact hs0 this

variable {a b c : ι}

/-- `(1ₐ + 1_b) + 1_c ≠ 1ₐ + (1_b + 1_c)`: not associative once there are three arms. -/
theorem not_associative_of_three (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∀ x y z : NPod ι, x + y + z = x + (y + z) := by
  intro h
  have := h (pt a 1 zero_le_one) (pt b 1 zero_le_one) (pt c 1 zero_le_one)
  rw [pt_add_pt_self hab, pt_add_pt_self hbc, zero_add, add_zero] at this
  exact pt_ne_pt (Ne.symm hac) _ _ one_ne_zero this

/-- With at least three arms the addition is not associative. -/
theorem not_associative (h3 : 2 < Fintype.card ι) :
    ¬ ∀ x y z : NPod ι, x + y + z = x + (y + z) := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp h3
  exact not_associative_of_three hab hac hbc

/-- With exactly two arms every three points lie on one line, so the addition is associative
(it is `(ℝ, +)`). -/
theorem associative_of_card_eq_two (h2 : Fintype.card ι = 2) (x y z : NPod ι) :
    x + y + z = x + (y + z) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hall : ∀ l : ι, l = i ∨ l = j := by
    intro l
    by_contra hl
    push Not at hl
    have : 2 < Fintype.card ι :=
      Fintype.two_lt_card_iff.mpr ⟨i, j, l, hij, Ne.symm hl.1, Ne.symm hl.2⟩
    omega
  have hon : ∀ v : NPod ι, OnLine i j v.1 := fun v l h1 h2 =>
    ((hall l).elim h1 h2).elim
  exact assoc_on_line hij (hon x) (hon y) (hon z)

/-- **The addition is associative iff there are exactly two arms.** -/
theorem associative_iff_card_eq_two :
    (∀ x y z : NPod ι, x + y + z = x + (y + z)) ↔ Fintype.card ι = 2 := by
  refine ⟨fun h => ?_, associative_of_card_eq_two⟩
  have h1 : 1 < Fintype.card ι := Fintype.one_lt_card
  by_contra h2
  exact not_associative (by omega) h

lemma pt_add_pt_of_le' {i j : ι} (hij : i ≠ j) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hts : t ≤ s) : pt j t ht + pt i s hs = pt i (s - t) (by linarith) := by
  rw [add_comm']; exact pt_add_pt_of_le hij hs ht hts

/-- Moufang M1, `z + (x + (z + y)) = ((z + x) + z) + y`, fails:
`x = 1ₐ, y = 2_b, z = 1_c`. -/
theorem not_moufang₁ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∀ x y z : NPod ι, z + (x + (z + y)) = z + x + z + y := by
  intro h
  have := h (pt a 1 zero_le_one) (pt b 2 zero_le_two) (pt c 1 zero_le_one)
  rw [pt_add_pt_of_le' hbc zero_le_two zero_le_one one_le_two,
    pt_congr b (by norm_num : (2 : ℝ) - 1 = 1) _ zero_le_one, pt_add_pt_self hab, add_zero,
    pt_add_pt_self (Ne.symm hac), zero_add,
    pt_add_pt_of_le' hbc zero_le_two zero_le_one one_le_two,
    pt_congr b (by norm_num : (2 : ℝ) - 1 = 1) _ zero_le_one] at this
  exact pt_ne_pt (Ne.symm hbc) _ _ one_ne_zero this

/-- Moufang M2, `x + (z + (y + z)) = ((x + z) + y) + z`, fails:
`x = 1ₐ, y = 2_b, z = 1_c`. -/
theorem not_moufang₂ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∀ x y z : NPod ι, x + (z + (y + z)) = x + z + y + z := by
  intro h
  have := h (pt a 1 zero_le_one) (pt b 2 zero_le_two) (pt c 1 zero_le_one)
  rw [pt_add_pt_of_le hbc zero_le_two zero_le_one one_le_two,
    pt_congr b (by norm_num : (2 : ℝ) - 1 = 1) _ zero_le_one,
    pt_add_pt_self (Ne.symm hbc), add_zero, pt_add_pt_self hac, zero_add,
    pt_add_pt_of_le hbc zero_le_two zero_le_one one_le_two,
    pt_congr b (by norm_num : (2 : ℝ) - 1 = 1) _ zero_le_one] at this
  exact pt_ne_pt hab _ _ one_ne_zero this

/-- Moufang M3, `(z + x) + (y + z) = (z + (x + y)) + z`, fails:
`x = 1ₐ, y = 1_b, z = 1_c`. -/
theorem not_moufang₃ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∀ x y z : NPod ι, z + x + (y + z) = z + (x + y) + z := by
  intro h
  have := h (pt a 1 zero_le_one) (pt b 1 zero_le_one) (pt c 1 zero_le_one)
  rw [pt_add_pt_self (Ne.symm hac), pt_add_pt_self hbc, pt_add_pt_self hab, add_zero,
    add_zero, pt_add_pt_same] at this
  exact pt_ne_zero c _ (by norm_num) this.symm

/-- Moufang M4, `(z + x) + (y + z) = z + ((x + y) + z)`, fails:
`x = 1ₐ, y = 1_b, z = 1_c`. -/
theorem not_moufang₄ (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∀ x y z : NPod ι, z + x + (y + z) = z + (x + y + z) := by
  intro h
  have := h (pt a 1 zero_le_one) (pt b 1 zero_le_one) (pt c 1 zero_le_one)
  rw [pt_add_pt_self (Ne.symm hac), pt_add_pt_self hbc, pt_add_pt_self hab, add_zero,
    zero_add, pt_add_pt_same] at this
  exact pt_ne_zero c _ (by norm_num) this.symm

/-- `1ₐ + 5_c = 4_c = 1_b + 5_c`: no cancellation, so no division. -/
theorem not_add_right_injective (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ Function.Injective (fun x : NPod ι => x + pt c 5 (by norm_num)) := by
  intro h
  have e1 := pt_add_pt_of_le' (Ne.symm hac) (by norm_num : (0 : ℝ) ≤ 5) zero_le_one
    (by norm_num : (1 : ℝ) ≤ 5)
  have e2 := pt_add_pt_of_le' (Ne.symm hbc) (by norm_num : (0 : ℝ) ≤ 5) zero_le_one
    (by norm_num : (1 : ℝ) ≤ 5)
  exact pt_ne_pt hab zero_le_one zero_le_one one_ne_zero (h (e1.trans e2.symm))

/-! ### Repeated sums -/

/-- `n • x = x + x + ⋯ + x` (`n` copies, left-nested; `0 • x = 0`). -/
def nsmulP : ℕ → NPod ι → NPod ι
  | 0, _ => 0
  | n + 1, x => nsmulP n x + x

instance : SMul ℕ (NPod ι) := ⟨nsmulP⟩

omit [DecidableEq ι] in
@[simp] lemma zero_nsmulP (x : NPod ι) : (0 : ℕ) • x = 0 := rfl
omit [DecidableEq ι] in
lemma succ_nsmulP (n : ℕ) (x : NPod ι) : (n + 1) • x = n • x + x := rfl

/-- Repeated sums stay on the line of `x`, and the line coordinate scales by `n`. -/
theorem nsmulP_line {i j : ι} (hij : i ≠ j) {x : NPod ι} (hx : OnLine i j x.1) (n : ℕ) :
    OnLine i j (n • x).1 ∧ φ i j (n • x).1 = n * φ i j x.1 := by
  induction n with
  | zero => exact ⟨fun l _ _ => rfl, by simp [φ]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := line_add hij ih.1 hx
    rw [succ_nsmulP]
    exact ⟨h1, by rw [h2, ih.2]; push_cast; ring⟩

/-- `n • (x + y) = n • x + n • y`. -/
theorem nsmulP_add (n : ℕ) (x y : NPod ι) : n • (x + y) = n • x + n • y := by
  obtain ⟨i, j, hij, hx, hy⟩ := exists_common_line x y
  obtain ⟨hxy, hφxy⟩ := line_add hij hx hy
  obtain ⟨h1, h1φ⟩ := nsmulP_line hij hxy n
  obtain ⟨h2, h2φ⟩ := nsmulP_line hij hx n
  obtain ⟨h3, h3φ⟩ := nsmulP_line hij hy n
  obtain ⟨h4, h4φ⟩ := line_add hij h2 h3
  exact Subtype.ext <| line_inj hij (n • (x + y)).2 (n • x + n • y).2 h1 h4
    (by rw [h1φ, h4φ, h2φ, h3φ, hφxy]; ring)

/-- `(r + s) • x = r • x + s • x`. -/
theorem add_nsmulP (r s : ℕ) (x : NPod ι) : (r + s) • x = r • x + s • x := by
  obtain ⟨i, j, hij, hx, -⟩ := exists_common_line x x
  obtain ⟨h1, h1φ⟩ := nsmulP_line hij hx (r + s)
  obtain ⟨h2, h2φ⟩ := nsmulP_line hij hx r
  obtain ⟨h3, h3φ⟩ := nsmulP_line hij hx s
  obtain ⟨h4, h4φ⟩ := line_add hij h2 h3
  exact Subtype.ext <| line_inj hij ((r + s) • x).2 (r • x + s • x).2 h1 h4
    (by rw [h1φ, h4φ, h2φ, h3φ]; push_cast; ring)

/-- `(r * s) • x = r • (s • x)`. -/
theorem mul_nsmulP (r s : ℕ) (x : NPod ι) : (r * s) • x = r • (s • x) := by
  obtain ⟨i, j, hij, hx, -⟩ := exists_common_line x x
  obtain ⟨h1, h1φ⟩ := nsmulP_line hij hx (r * s)
  obtain ⟨h2, h2φ⟩ := nsmulP_line hij hx s
  obtain ⟨h3, h3φ⟩ := nsmulP_line hij h2 r
  exact Subtype.ext <| line_inj hij ((r * s) • x).2 (r • (s • x)).2 h1 h3
    (by rw [h1φ, h3φ, h2φ]; push_cast; ring)

omit [DecidableEq ι] in
/-- `1 • x = x`. -/
@[simp] theorem one_nsmulP (x : NPod ι) : (1 : ℕ) • x = x := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, succ_nsmulP, zero_nsmulP, zero_add]

omit [DecidableEq ι] in
/-- `r • 0 = 0`. -/
@[simp] theorem nsmulP_zero (r : ℕ) : r • (0 : NPod ι) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [succ_nsmulP, ih, add_zero]

lemma nsmulP_pt (m : ℕ) (i : ι) (s : ℝ) (hs : 0 ≤ s) :
    nsmulP m (pt i s hs) = pt i ((m : ℝ) * s) (by positivity) := by
  obtain ⟨k, hk⟩ := exists_ne i
  obtain ⟨hmk, hφ⟩ := nsmulP_line (Ne.symm hk) (x := pt i s hs) (single_onLine_left i k s) m
  change OnLine i k (nsmulP m (pt i s hs)).1 at hmk
  change φ i k (nsmulP m (pt i s hs)).1 = (m : ℝ) * φ i k (pt i s hs).1 at hφ
  exact Subtype.ext <| line_inj (Ne.symm hk) (nsmulP m (pt i s hs)).2
    (pt i ((m : ℝ) * s) (by positivity)).2 hmk (single_onLine_left i k _)
    (by rw [hφ]; simp [φ, hk])

omit [DecidableEq ι] in
lemma continuous_nsmulP (m : ℕ) : Continuous (nsmulP m : NPod ι → NPod ι) := by
  induction m with
  | zero => simpa [nsmulP] using (continuous_const : Continuous fun _ : NPod ι => (0 : NPod ι))
  | succ m ih =>
    exact (continuous_add'.comp (ih.prodMk continuous_id)).congr fun x => by simp [nsmulP]

lemma nsmulP_bijective {m : ℕ} (hm : m ≠ 0) :
    Function.Bijective (nsmulP m : NPod ι → NPod ι) := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  constructor
  · intro x y hxy
    obtain ⟨i, j, hij, hxk, hyk⟩ := exists_common_line x y
    obtain ⟨_, hφx⟩ := nsmulP_line hij hxk m
    obtain ⟨_, hφy⟩ := nsmulP_line hij hyk m
    change φ i j (nsmulP m x).1 = (m : ℝ) * φ i j x.1 at hφx
    change φ i j (nsmulP m y).1 = (m : ℝ) * φ i j y.1 at hφy
    have hφ : φ i j x.1 = φ i j y.1 := by
      have h := congrArg (fun z : NPod ι => φ i j z.1) hxy
      rw [hφx, hφy] at h
      exact mul_left_cancel₀ hmR h
    exact Subtype.ext (line_inj hij x.2 y.2 hxk hyk hφ)
  · intro y
    obtain ⟨i, s, hs, rfl⟩ := eq_pt y
    refine ⟨pt i (s / (m : ℝ)) (by positivity), ?_⟩
    rw [nsmulP_pt]
    exact pt_congr i (by field_simp) _ _

lemma iterate_nsmulP (m d : ℕ) (x : NPod ι) :
    (nsmulP m)^[d] x = nsmulP (m ^ d) x := by
  induction d with
  | zero => simp [nsmulP]
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih]
    have hcomp : nsmulP m (nsmulP (m ^ d) x) = nsmulP (m * m ^ d) x :=
      (mul_nsmulP m (m ^ d) x).symm
    rw [hcomp, pow_succ, mul_comm]

lemma nsmulP_fixed_of_gt_one {m : ℕ} (hm : 1 < m) {x : NPod ι}
    (hfix : nsmulP m x = x) : x = 0 := by
  obtain ⟨i, s, hs, rfl⟩ := eq_pt x
  rw [nsmulP_pt] at hfix
  have hcoord := congrArg (fun z : NPod ι => z.1 i) hfix
  have hcoord' : (m : ℝ) * s = s := by simpa [pt] using hcoord
  have hmR : 1 < (m : ℝ) := by exact_mod_cast hm
  have hs0 : s = 0 := by nlinarith
  subst hs0
  exact Subtype.ext (by simp)

theorem nsmulP_no_cycles {m : ℕ} (hm : m ≠ 0) (x : NPod ι) (d : ℕ) (hd : 0 < d)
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

/-- Right action `x • r := r • x` (ℕ is commutative). -/
instance : SMul ℕᵐᵒᵖ (NPod ι) := ⟨fun r x => r.unop • x⟩

omit [DecidableEq ι] in
@[simp] lemma left_right_nsmul_eq (r : ℕ) (x : NPod ι) : MulOpposite.op r • x = r • x := rfl

/-- **The `N`-pod is an `ℕ`-semibimodule.** -/
instance : MagmaSemiBiModuleSingleSemiring ℕ (NPod ι) where
  left_smul_add := nsmulP_add
  add_left_smul := add_nsmulP
  mul_left_smul := mul_nsmulP
  one_left_smul := one_nsmulP
  zero_left_smul := zero_nsmulP
  left_smul_zero := nsmulP_zero
  right_smul_add x y r := by simp only [left_right_nsmul_eq]; exact nsmulP_add r x y
  add_right_smul x r s := by simp only [left_right_nsmul_eq]; exact add_nsmulP r s x
  mul_right_smul x r s := by
    simp only [left_right_nsmul_eq]; rw [mul_comm]; exact mul_nsmulP s r x
  one_right_smul x := by simp only [left_right_nsmul_eq]; exact one_nsmulP x
  zero_right_smul x := by simp only [left_right_nsmul_eq]; exact zero_nsmulP x
  right_smul_zero r := by simp only [left_right_nsmul_eq]; exact nsmulP_zero r
  smul_comm r s x := by
    simp only [left_right_nsmul_eq]; rw [← mul_nsmulP, ← mul_nsmulP, mul_comm]

end

noncomputable section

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

abbrev Moving (σ : Equiv.Perm (NPod ι)) := { x : (NPod ι) // σ x ≠ x }

-- 1. `ℤ`-action on `Moving σ` via `Multiplicative ℤ`
@[instance_reducible]
def zAction (σ : Equiv.Perm (NPod ι)) : MulAction (Multiplicative ℤ) (Moving σ) where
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

abbrev Orbit (σ : Equiv.Perm (NPod ι)) :=
  Quotient (@MulAction.orbitRel (Multiplicative ℤ) (Moving σ) _ (zAction σ))

-- 2. Freeness on `Moving σ` from "no non-trivial finite cycles"
-- Here "no non-trivial finite cycles" means: any periodic point `(σ ^ d) x = x` for `d > 0`
-- is actually a fixed point `σ x = x` (or has period `d = 1`).
omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
lemma h_free_of_no_cycles (σ : Equiv.Perm (NPod ι))
    (h_no_cycles : ∀ (x : (NPod ι)) (d : ℕ), 0 < d → (σ ^ d) x = x → σ x = x)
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
noncomputable def orbitEquiv (σ : Equiv.Perm (NPod ι))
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
omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
lemma orbitEquiv_apply_sigma (σ : Equiv.Perm (NPod ι))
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
omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
lemma nonempty_orbit_equiv_of_continuum (σ : Equiv.Perm (NPod ι)) (n : ℕ) (hn : 0 < n)
    (hcard : Cardinal.mk (Orbit σ) = Cardinal.continuum) :
    Nonempty (Orbit σ ≃ Orbit σ × Fin n) := by
  apply Cardinal.eq.mp
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hcard, Cardinal.mk_fintype, Fintype.card_fin]
  have hn_ne : (n : Cardinal) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hn_le : (n : Cardinal) ≤ Cardinal.continuum :=
    Cardinal.natCast_lt_aleph0.le.trans Cardinal.aleph0_le_continuum
  exact (Cardinal.mul_eq_left Cardinal.aleph0_le_continuum hn_le hn_ne).symm

-- 2. Deduce `#(Orbit σ) = 𝔠` from `#(Moving σ) = 𝔠` (using `Moving σ ≃ Orbit σ × ℤ`)
omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
lemma orbit_card_eq_continuum (σ : Equiv.Perm (NPod ι))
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
omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
lemma exists_orbit_split (σ : Equiv.Perm (NPod ι)) (n : ℕ) (hn : 0 < n)
    (h_free : ∀ (x : Moving σ) (k : ℤ), (σ ^ k) x.1 = x.1 → k = 0)
    (h_nonempty_continuum : Nonempty (Moving σ) → Cardinal.mk (Moving σ) = Cardinal.continuum) :
    Nonempty (Orbit σ ≃ Orbit σ × Fin n) := by
  by_cases hne : Nonempty (Moving σ)
  · exact nonempty_orbit_equiv_of_continuum σ n hn
      (orbit_card_eq_continuum σ h_free (h_nonempty_continuum hne))
  · rw [not_nonempty_iff] at hne
    have horb : IsEmpty (Orbit σ) := ⟨fun o => hne.false (Quotient.out o)⟩
    exact ⟨Equiv.equivOfIsEmpty (Orbit σ) (Orbit σ × Fin n)⟩

omit [DecidableEq ι] [Nontrivial ι] in
lemma exists_perm_root_of_orbit_equiv (σ : Equiv.Perm (NPod ι)) (n : ℕ) (hn : Nat.succ 0 ≤ n)
    (h_free : ∀ (x : Moving σ) (k : ℤ), (σ ^ k) x.1 = x.1 → k = 0)
    {I : Type*} (e_orb : Orbit σ ≃ I × Fin n) :
    ∃ τ : Equiv.Perm (NPod ι), τ ^ n = σ := by
  let e : Moving σ ≃ I × Fin n × ℤ :=
    (orbitEquiv σ h_free).trans ((Equiv.prodCongr e_orb (Equiv.refl ℤ)).trans (Equiv.prodAssoc I (Fin n) ℤ))
  let τM : Equiv.Perm (Moving σ) := Equiv.permCongr e.symm (rootPerm I n hn)
  let τ : Equiv.Perm (NPod ι) := Equiv.Perm.extendDomain τM (Equiv.refl (Moving σ))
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
    ∃ g : (NPod ι) → (NPod ι), (nsmulP n) ∘ g = nsmulP m := by
  let e : (NPod ι) ≃ (NPod ι) := Equiv.ofBijective (nsmulP n) (nsmulP_bijective hn)
  refine ⟨e.symm ∘ nsmulP m, ?_⟩
  funext x
  change e (e.symm (nsmulP m x)) = nsmulP m x
  exact e.apply_symm_apply _

theorem exists_g (P : NNRat → ((NPod ι) → (NPod ι)) → Prop)
    (is_integer : ∀ (q : NNRat), q.den = 1 → P q (nsmulP q.num))
    (h_spec : ∀ (q : NNRat) (g : (NPod ι) → (NPod ι)),
      (nsmulP q.den) ∘ g = nsmulP q.num → P q g) :
    ∀ q : NNRat, ∃ g : (NPod ι) → (NPod ι), P q g := by
  intro q
  by_cases h : q.den = 1
  · exact ⟨nsmulP q.num, is_integer q h⟩
  · obtain ⟨g, h_eq⟩ := build_g (ι := ι) q.den q.num q.val.den_nz
    exact ⟨g, h_spec q g h_eq⟩

open Cardinal Topology

instance : PerfectSpace (NPod ι) := by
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
    change dist (Pi.single i t : V ι) (Pi.single i s : V ι) ≤ ε / 2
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
      simpa [y, pt, t] using congrArg (fun z : (NPod ι) => z.1 i) h
    linarith
  exact ⟨y, ⟨hball hyball, Set.mem_univ _⟩, hne⟩

lemma moving_cardinal_eq_continuum
    (σ : Equiv.Perm (NPod ι)) (hcont : Continuous σ)
    (hne : Nonempty (Moving σ)) :
    Cardinal.mk (Moving σ) = Cardinal.continuum := by
  -- 1. `U := { x | σ x ≠ x }` is open
  have hopen : IsOpen { x : (NPod ι) | σ x ≠ x } := isOpen_ne_fun hcont continuous_id
  -- 2. Upper bound: `#(Moving σ) ≤ #(NPod ι) ≤ 𝔠`
  have hplec_le : Cardinal.mk (NPod ι) ≤ Cardinal.continuum := by
    let B := TopologicalSpace.countableBasis (NPod ι)
    have hB_count : B.Countable := TopologicalSpace.countable_countableBasis (NPod ι)
    have hinj : Function.Injective (fun x : (NPod ι) => ({ U : B | x ∈ (U : Set (NPod ι)) } : Set B)) := by
      intro x y hxy
      by_contra hne_xy
      have hbasis := TopologicalSpace.isBasis_countableBasis (NPod ι)
      rcases t2_separation hne_xy with ⟨V, W, hVopen, hWopen, hxV, hyW, hdisj⟩
      rcases hbasis.mem_nhds_iff.mp (hVopen.mem_nhds hxV) with ⟨U, hUB, hxU, hUV⟩
      have hmem : (⟨U, hUB⟩ : B) ∈ ({ U : B | x ∈ (U : Set (NPod ι)) } : Set B) := hxU
      dsimp only at hxy
      rw [hxy] at hmem
      exact Set.disjoint_left.mp hdisj (hUV hmem) hyW
    calc Cardinal.mk (NPod ι)
        ≤ Cardinal.mk (Set B) := Cardinal.mk_le_of_injective hinj
      _ = 2 ^ Cardinal.mk B := Cardinal.mk_set
      _ ≤ 2 ^ Cardinal.aleph0 := Cardinal.power_le_power_left (by norm_num) hB_count.le_aleph0
      _ = Cardinal.continuum := Cardinal.two_power_aleph0
  have hle : Cardinal.mk (Moving σ) ≤ Cardinal.continuum :=
    (Cardinal.mk_subtype_le _).trans hplec_le
    -- 3. Lower bound: `Moving σ` is open in `(NPod ι)`, hence `PolishSpace (Moving σ)`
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
    ∀ q : NNRat, ∃ g : (NPod ι) → (NPod ι), (nsmulP q.den) ∘ g = nsmulP q.num := by
  refine exists_g (fun q g => (nsmulP q.den) ∘ g = nsmulP q.num) ?_ ?_
  · intro q hden
    rw [hden]
    funext x
    change (1 : ℕ) • (q.num • x) = q.num • x
    rw [one_nsmulP]
  · intro q g hroot
    exact hroot

/-- Choose the map whose natural denominator scaling recovers the numerator scaling. -/
noncomputable def nnqsmulP (q : NNRat) (x : (NPod ι)) : (NPod ι) :=
  if _h : q.den = 1 then nsmulP q.num x else Classical.choose (exists_nnqsmulP (ι := ι) q) x

theorem nnqsmulP_denominator_spec (q : NNRat) :
    (nsmulP q.den) ∘ (nnqsmulP (ι := ι) q) = nsmulP q.num := by
  by_cases hden : q.den = 1
  · have hfun : nnqsmulP (ι := ι) q = nsmulP q.num := by
      funext x
      simp [nnqsmulP, hden]
    rw [hfun, hden]
    funext x
    change (1 : ℕ) • (q.num • x) = q.num • x
    rw [one_nsmulP]
  · have hfun : nnqsmulP (ι := ι) q = Classical.choose (exists_nnqsmulP (ι := ι) q) := by
      funext x
      simp [nnqsmulP, hden]
    rw [hfun]
    exact Classical.choose_spec (exists_nnqsmulP (ι := ι) q)

lemma nnrat_cast_mul_den (q : NNRat) :
    (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by
  rw [NNRat.cast_def]
  simp [NNRat.num, NNRat.den]

noncomputable instance : SMul NNRat (NPod ι) := ⟨nnqsmulP⟩

@[simp] lemma nnqsmulP_smul (q : NNRat) (x : (NPod ι)) : q • x = nnqsmulP q x := rfl

/-- The chosen denominator-clearing map is the usual nonnegative rational scaling. -/
def nnqsmulPCoord (q : NNRat) (x : (NPod ι)) : (NPod ι) :=
  ⟨fun i => (q : ℝ) * x.1 i,
    ⟨fun i => mul_nonneg (by positivity) (x.2.1 i), fun i j hij => by
      rcases x.2.2 i j hij with hi | hj
      · left; simp [hi]
      · right; simp [hj]⟩⟩

omit [Fintype ι] [Nontrivial ι] in
lemma nnqsmulPCoord_pt (q : NNRat) (i : ι) (s : ℝ) (hs : 0 ≤ s) :
    nnqsmulPCoord q (pt i s hs) = pt i ((q : ℝ) * s) (by positivity) := by
  apply Subtype.ext
  funext j
  simp [nnqsmulPCoord, pt, Pi.single_apply]

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
lemma nnqsmulPCoord_line {q : NNRat} {i j : ι} {x : (NPod ι)} (hx : OnLine i j x.1) :
    OnLine i j (nnqsmulPCoord q x).1 ∧
      φ i j (nnqsmulPCoord q x).1 = (q : ℝ) * φ i j x.1 := by
  refine ⟨fun l h1 h2 => by simp [nnqsmulPCoord, hx l h1 h2], ?_⟩
  simp [φ, nnqsmulPCoord]
  ring

lemma nnqsmulPCoord_den (q : NNRat) (x : (NPod ι)) :
    nsmulP q.den (nnqsmulPCoord q x) = nsmulP q.num x := by
  obtain ⟨i, s, hs, hx⟩ := eq_single x.2
  have hx' : x = pt i s hs := Subtype.ext hx
  subst x
  rw [nnqsmulPCoord_pt, nsmulP_pt, nsmulP_pt]
  apply Subtype.ext
  change (Pi.single i ((q.den : ℝ) * ((q : ℝ) * s)) : V ι) =
    (Pi.single i ((q.num : ℝ) * s) : V ι)
  have hscale : (q.den : ℝ) * ((q : ℝ) * s) = (q.num : ℝ) * s := by
    calc
      (q.den : ℝ) * ((q : ℝ) * s) = ((q : ℝ) * (q.den : ℝ)) * s := by ring
      _ = (q.num : ℝ) * s := by rw [nnrat_cast_mul_den]
  rw [hscale]

lemma nnqsmulP_eq_coord (q : NNRat) : nnqsmulP (ι := ι) q = nnqsmulPCoord q := by
  funext x
  apply (nsmulP_bijective (ι := ι) q.val.den_nz).1
  calc
    nsmulP q.den (nnqsmulP q x) = nsmulP q.num x := by
      exact congrFun (nnqsmulP_denominator_spec q) x
    _ = nsmulP q.den (nnqsmulPCoord q x) := (nnqsmulPCoord_den q x).symm

@[simp] lemma natural_number_reduction_nnqsmulP (x : (NPod ι)) (q : NNRat) (h : q.den == 1) :
    q • x = q.num • x := by
  have hden : q.den = 1 := beq_iff_eq.mp h
  change nnqsmulP q x = nsmulP q.num x
  simp [nnqsmulP, hden]

lemma zero_nnqsmulP (x : (NPod ι)) : (0 : NNRat) • x = 0 := by
  rw [natural_number_reduction_nnqsmulP x 0 rfl]
  exact zero_nsmulP x

lemma one_nnqsmulP (x : (NPod ι)) : (1 : NNRat) • x = x := by
  rw [natural_number_reduction_nnqsmulP x 1 rfl]
  exact one_nsmulP x

lemma nnqsmulPCoord_add (r : NNRat) (x y : (NPod ι)) :
    nnqsmulPCoord r (x + y) = nnqsmulPCoord r x + nnqsmulPCoord r y := by
  obtain ⟨i, j, hij, hx, hy⟩ := exists_common_line x y
  obtain ⟨hxy, hφxy⟩ := line_add hij hx hy
  obtain ⟨h1, h1φ⟩ := nnqsmulPCoord_line hxy
  obtain ⟨h2, h2φ⟩ := nnqsmulPCoord_line hx
  obtain ⟨h3, h3φ⟩ := nnqsmulPCoord_line hy
  obtain ⟨h4, h4φ⟩ := line_add hij h2 h3
  exact Subtype.ext <| line_inj hij (nnqsmulPCoord r (x + y)).2
    (nnqsmulPCoord r x + nnqsmulPCoord r y).2 h1 h4
    (by rw [h1φ, h4φ, h2φ, h3φ, hφxy]; ring)

lemma nnqsmulP_add (r : NNRat) (x y : (NPod ι)) : r • (x + y) = r • x + r • y := by
  simpa only [nnqsmulP_smul, nnqsmulP_eq_coord] using nnqsmulPCoord_add r x y

lemma nnqsmulPCoord_add_scalar (r s : NNRat) (x : (NPod ι)) :
    nnqsmulPCoord (r + s) x = nnqsmulPCoord r x + nnqsmulPCoord s x := by
  obtain ⟨i, j, hij, hx, -⟩ := exists_common_line x x
  obtain ⟨h1, h1φ⟩ := nnqsmulPCoord_line hx (q := r + s)
  obtain ⟨h2, h2φ⟩ := nnqsmulPCoord_line hx (q := r)
  obtain ⟨h3, h3φ⟩ := nnqsmulPCoord_line hx (q := s)
  obtain ⟨h4, h4φ⟩ := line_add hij h2 h3
  exact Subtype.ext <| line_inj hij (nnqsmulPCoord (r + s) x).2
    (nnqsmulPCoord r x + nnqsmulPCoord s x).2 h1 h4
    (by rw [h1φ, h4φ, h2φ, h3φ]; push_cast; ring)

lemma add_nnqsmulP (r s : NNRat) (x : (NPod ι)) : (r + s) • x = r • x + s • x := by
  simpa only [nnqsmulP_smul, nnqsmulP_eq_coord] using nnqsmulPCoord_add_scalar r s x

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
lemma nnqsmulPCoord_mul (r s : NNRat) (x : (NPod ι)) :
    nnqsmulPCoord (r * s) x = nnqsmulPCoord r (nnqsmulPCoord s x) := by
  apply Subtype.ext
  funext i
  simp [nnqsmulPCoord]
  ring

lemma mul_nnqsmulP (r s : NNRat) (x : (NPod ι)) : (r * s) • x = r • s • x := by
  simpa only [nnqsmulP_smul, nnqsmulP_eq_coord] using nnqsmulPCoord_mul r s x

lemma nnqsmulP_zero (q : NNRat) : q • (0 : (NPod ι)) = 0 := by
  conv_lhs =>
    arg 2
    rw [← zero_nnqsmulP (0 : (NPod ι))]
  rw [←mul_nnqsmulP, mul_zero, zero_nnqsmulP]

noncomputable instance : SMul NNRatᵐᵒᵖ (NPod ι) := ⟨fun q x => nnqsmulP q.unop x⟩

@[simp] lemma op_nnqsmulP_eq (q : NNRat) (x : (NPod ι)) :
    MulOpposite.op q • x = q • x := rfl

@[simp] lemma left_right_nnqsmul_eq (q: NNRat) (x : (NPod ι)) : MulOpposite.op q • x = q • x := rfl

/-- **Pleccatives form a `NNRat`-semibimodule.** -/
instance : MagmaSemiBiModuleSingleSemiring NNRat (NPod ι) where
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

noncomputable def nnrsmulP: NNReal → (NPod ι) → (NPod ι)
  | r, x => limUnder atTop
    (fun n => (nnqsmulP ∘ (approxNNRatSeq r)) n x)

    /-- Explicit coordinatewise `NNReal`-scaling on the tripod. -/
def nnrsmulPCoord (r : NNReal) (x : (NPod ι)) : (NPod ι) :=
  ⟨fun i => (r : ℝ) * x.1 i,
    ⟨fun i => mul_nonneg r.2 (x.2.1 i), fun i j hij => by
      rcases x.2.2 i j hij with hi | hj
      · left; simp [hi]
      · right; simp [hj]⟩⟩

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
lemma nnrsmulPCoord_line {r : NNReal} {i j : ι} {x : (NPod ι)} (hx : OnLine i j x.1) :
    OnLine i j (nnrsmulPCoord r x).1 ∧
      φ i j (nnrsmulPCoord r x).1 = (r : ℝ) * φ i j x.1 := by
  refine ⟨fun l h1 h2 => by simp [nnrsmulPCoord, hx l h1 h2], ?_⟩
  simp [φ, nnrsmulPCoord]
  ring

/-- If `q : ℕ → ℚ≥0` tends to `r : ℝ≥0`, then `nnqsmulP (q n) x` tends to `nnrsmulPCoord r x`. -/
theorem tendsto_nnqsmulP (r : NNReal) (x : (NPod ι)) {q : ℕ → NNRat}
    (hq : Tendsto (fun n => (q n : NNReal)) atTop (𝓝 r)) :
    Tendsto (fun n => nnqsmulP (q n) x) atTop (𝓝 (nnrsmulPCoord r x)) := by
  rw [tendsto_subtype_rng]
  refine tendsto_pi_nhds.mpr fun i => ?_
  have hqR : Tendsto (fun n => ((q n : NNRat) : ℝ)) atTop (𝓝 (r : ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp hq
  simpa [nnqsmulP_eq_coord, nnqsmulPCoord, nnrsmulPCoord] using hqR.mul_const (x.1 i)

/-- Consequently, `nnrsmulP r x` equals `nnrsmulPCoord r x` whenever `approxNNRatSeq r`
converges to `r`. -/
theorem nnrsmulP_eq_coord (r : NNReal) (x : (NPod ι))
    (happrox : Tendsto (fun n => (approxNNRatSeq r n : NNReal)) atTop (𝓝 r)) :
    nnrsmulP r x = nnrsmulPCoord r x :=
  (tendsto_nnqsmulP r x happrox).limUnder_eq

noncomputable instance : SMul NNReal (NPod ι) := ⟨nnrsmulP⟩

@[simp] lemma nnrsmulP_smul (r : NNReal) (x : (NPod ι)) : r • x = nnrsmulP r x := rfl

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

lemma nnrsmulP_eq_coord' (r : NNReal) (x : (NPod ι)) :
    nnrsmulP r x = nnrsmulPCoord r x :=
  nnrsmulP_eq_coord r x (tendsto_approxNNRatSeq r)

lemma zero_nnrsmulP (x : (NPod ι)) : (0 : NNReal) • x = 0 := by
  rw [nnrsmulP_smul, nnrsmulP_eq_coord']
  apply Subtype.ext
  funext i
  simp [nnrsmulPCoord]

lemma one_nnrsmulP (x : (NPod ι)) : (1 : NNReal) • x = x := by
  rw [nnrsmulP_smul, nnrsmulP_eq_coord']
  apply Subtype.ext
  funext i
  simp [nnrsmulPCoord]

lemma nnrsmulPCoord_add (r : NNReal) (x y : (NPod ι)) :
    nnrsmulPCoord r (x + y) = nnrsmulPCoord r x + nnrsmulPCoord r y := by
  obtain ⟨i, j, hij, hx, hy⟩ := exists_common_line x y
  obtain ⟨hxy, hφxy⟩ := line_add hij hx hy
  obtain ⟨h1, h1φ⟩ := nnrsmulPCoord_line hxy
  obtain ⟨h2, h2φ⟩ := nnrsmulPCoord_line hx
  obtain ⟨h3, h3φ⟩ := nnrsmulPCoord_line hy
  obtain ⟨h4, h4φ⟩ := line_add hij h2 h3
  exact Subtype.ext <| line_inj hij (nnrsmulPCoord r (x + y)).2
    (nnrsmulPCoord r x + nnrsmulPCoord r y).2 h1 h4
    (by rw [h1φ, h4φ, h2φ, h3φ, hφxy]; ring)

lemma nnrsmulP_add (r : NNReal) (x y : (NPod ι)) : r • (x + y) = r • x + r • y := by
  simpa only [nnrsmulP_smul, nnrsmulP_eq_coord'] using nnrsmulPCoord_add r x y

lemma nnrsmulPCoord_add_scalar (r' s : NNReal) (x : (NPod ι)) :
    nnrsmulPCoord (r' + s) x = nnrsmulPCoord r' x + nnrsmulPCoord s x := by
  obtain ⟨i, j, hij, hx, -⟩ := exists_common_line x x
  obtain ⟨h1, h1φ⟩ := nnrsmulPCoord_line hx (r := r' + s)
  obtain ⟨h2, h2φ⟩ := nnrsmulPCoord_line hx (r := r')
  obtain ⟨h3, h3φ⟩ := nnrsmulPCoord_line hx (r := s)
  obtain ⟨h4, h4φ⟩ := line_add hij h2 h3
  exact Subtype.ext <| line_inj hij (nnrsmulPCoord (r' + s) x).2
    (nnrsmulPCoord r' x + nnrsmulPCoord s x).2 h1 h4
    (by rw [h1φ, h4φ, h2φ, h3φ]; push_cast; ring)

lemma add_nnrsmulP (r s : NNReal) (x : (NPod ι)) : (r + s) • x = r • x + s • x := by
  simpa only [nnrsmulP_smul, nnrsmulP_eq_coord'] using nnrsmulPCoord_add_scalar r s x

omit [Fintype ι] [DecidableEq ι] [Nontrivial ι] in
lemma nnrsmulPCoord_mul (r s : NNReal) (x : (NPod ι)) :
    nnrsmulPCoord (r * s) x = nnrsmulPCoord r (nnrsmulPCoord s x) := by
  apply Subtype.ext
  funext i
  simp [nnrsmulPCoord]
  ring

lemma mul_nnrsmulP (r s : NNReal) (x : (NPod ι)) : (r * s) • x = r • s • x := by
  simpa only [nnrsmulP_smul, nnrsmulP_eq_coord'] using nnrsmulPCoord_mul r s x

lemma nnrsmulP_zero (q : NNReal) : q • (0 : (NPod ι)) = 0 := by
  conv_lhs =>
    arg 2
    rw [← zero_nnrsmulP (0 : (NPod ι))]
  rw [←mul_nnrsmulP, mul_zero, zero_nnrsmulP]

noncomputable instance : SMul NNRealᵐᵒᵖ (NPod ι) := ⟨fun r x => nnrsmulP r.unop x⟩

@[simp] lemma op_nnrsmulP_eq (r : NNReal) (x : (NPod ι)) :
    MulOpposite.op r • x = r • x := rfl

@[simp] lemma left_right_nnrsmul_eq (r: NNReal) (x : (NPod ι)) : MulOpposite.op r • x = r • x := rfl

/-- **Pleccatives form a `NNReal`-semibimodule.** -/
instance : MagmaSemiBiModuleSingleSemiring NNReal (NPod ι) where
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

end

end NPod
