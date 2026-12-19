module

public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Metrizable.Basic
public import Mathlib.Data.Set.Card

/-!
# Polish ANR unital magmas with Ran-continuous inverses

A *Ran-invertible Polish ANR unital magma* is a type `T` with

* a complete separable metric (`PolishSpace`), which is an absolute neighbourhood retract
  for metrizable spaces (`IsANR`);
* a continuous addition with a two-sided unit `0` (`AddZeroClass`), no associativity;
* maps `ιL ιR : T → Ran(T)`, part of the data, picking for each `x` a nonempty finite set of
  left / right inverses: `ιL x + x = {0}` and `x + ιR x = {0}`.

## Conventions

* Additive notation; the unit is `0`.
* `Ran(T)` (nonempty finite subsets) is modelled inside `NonemptyCompacts T` with the
  Hausdorff metric. `IsRanContinuous ι` says: `ι x` is finite, its cardinality is bounded on
  compact sets, and `ι` is Hausdorff-continuous. For metric `T` this is equivalent to
  continuity into `Ran(T) = colim Ran_{≤n}(T)` with the colimit topology; that equivalence is
  not formalized here.
* `IsANR` quantifies over metrizable spaces in the same universe as `T`.
* Morphisms are *lax*: they send chosen inverses into chosen inverses
  (`LaxHom`); `LaxHom.IsStrict` asks for equality.

## Main results

* `isANR_of_tietze`: spaces satisfying Mathlib's `TietzeExtension` are ANRs.
* `image_add_ιR`, `image_ιL_add`: `x + ιR x = {0}` and `ιL x + x = {0}` as sets.
* `ιR_zero`, `ιL_zero`: the unit's only chosen inverse is itself.
* `left_eq_right_of_assoc`, `ιR_subsingleton_of_assoc`: with associativity the chosen
  inverses are unique and two-sided, i.e. associative examples are topological groups.
* `LaxHom.id`, `LaxHom.comp`.
* `MagmaLeftSemiModule R M`, `MagmaRightSemiModule M S`: left and right semimodule laws
  over semirings `R`, `S` for a unital additive magma `M`. `MagmaSemiBiModule R M S` adds
  the compatibility `(r • x) • s = r • (x • s)`, and `MagmaSemiBiModuleSingleSemiring R M`
  is the case `S = R`. Mathlib's `Module` needs associativity, so it is not used.
-/

@[expose] public section

universe u

open Set Topology TopologicalSpace Metric

namespace RanMagma

/-- `X` is an absolute neighbourhood retract for metrizable spaces. -/
def IsANR (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [MetrizableSpace Y] (A : Set Y), IsClosed A →
    ∀ f : C(A, X), ∃ U : Set Y, IsOpen U ∧ ∃ hAU : A ⊆ U,
      ∃ g : C(U, X), ∀ a : A, g ⟨a.1, hAU a.2⟩ = f a

theorem isANR_of_tietze (X : Type u) [TopologicalSpace X] [TietzeExtension.{u, u} X] :
    IsANR X := by
  intro Y _ _ A hA f
  let := metrizableSpaceMetric Y
  obtain ⟨g, hg⟩ := f.exists_restrict_eq hA
  refine ⟨univ, isOpen_univ, subset_univ A, g.comp ⟨Subtype.val, continuous_subtypeVal⟩, ?_⟩
  intro a
  have := congrArg (fun h : C(A, X) => h a) hg
  simpa using this

section Ran

variable {T : Type u} [MetricSpace T]

/-- Continuity of a finite-set-valued map `T → Ran(T)`. -/
structure IsRanContinuous (ι : T → NonemptyCompacts T) : Prop where
  finite : ∀ x, (ι x : Set T).Finite
  locallyBounded : ∀ K : Set T, IsCompact K → ∃ n : ℕ, ∀ x ∈ K, (ι x : Set T).ncard ≤ n
  continuous : Continuous ι

/-- A uniform bound on the number of points, with Hausdorff continuity, gives
Ran-continuity. -/
theorem IsRanContinuous.of_bounded {ι : T → NonemptyCompacts T} (n : ℕ)
    (hfin : ∀ x, (ι x : Set T).Finite) (hcard : ∀ x, (ι x : Set T).ncard ≤ n)
    (hcont : Continuous ι) : IsRanContinuous ι :=
  ⟨hfin, fun _ _ => ⟨n, fun x _ => hcard x⟩, hcont⟩

end Ran

/-- A Polish ANR unital magma (additive notation) with continuous addition. -/
structure IsPolishANRUnitalAddMagma (T : Type u) [MetricSpace T] [AddZeroClass T] : Prop where
  polish : PolishSpace T
  anr : IsANR T
  continuous_add : Continuous fun p : T × T => p.1 + p.2

/-- A Polish ANR unital magma together with Ran-continuous left and right inverses,
which are part of the data. -/
structure RanInvertibleAddMagma (T : Type u) [MetricSpace T] [AddZeroClass T] where
  isMagma : IsPolishANRUnitalAddMagma T
  ιL : T → NonemptyCompacts T
  ιR : T → NonemptyCompacts T
  ranL : IsRanContinuous ιL
  ranR : IsRanContinuous ιR
  right_inv : ∀ x, ∀ y ∈ (ιR x : Set T), x + y = 0
  left_inv : ∀ x, ∀ y ∈ (ιL x : Set T), y + x = 0

lemma perfectSpace_of_connected_nontrivial {T}
    [TopologicalSpace T] [T1Space T] [ConnectedSpace T] [Nontrivial T] :
    PerfectSpace T where
  univ_preperfect := by
    rw [preperfect_iff_nhds]
    intro x _ U hU
    by_contra h_no_other
    push Not at h_no_other
    have h_open : IsOpen ({x} : Set T) := by
      rw [isOpen_singleton_iff_nhds_eq_pure]
      refine le_antisymm ?_ (pure_le_nhds x)
      intro V hV
      rw [Filter.mem_pure] at hV
      refine Filter.mem_of_superset hU fun y hyU => ?_
      have hyx : y = x := h_no_other y ⟨hyU, Set.mem_univ y⟩
      rwa [hyx]
    have h_clopen : IsClopen ({x} : Set T) := ⟨isClosed_singleton, h_open⟩
    have h_eq := h_clopen.eq_univ (Set.singleton_nonempty x)
    rcases exists_ne x with ⟨z, hz⟩
    have : z ∈ ({x} : Set T) := h_eq.symm ▸ Set.mem_univ z
    exact hz (Set.mem_singleton_iff.mp this)

namespace RanInvertibleAddMagma

variable {T : Type u} [MetricSpace T] [AddZeroClass T] (M : RanInvertibleAddMagma T)

/-- `μ(x, ι_R x) = {0}`. -/
theorem image_add_ιR (x : T) : (fun y => x + y) '' (M.ιR x : Set T) = {0} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩; exact M.right_inv x y hy
  · rintro rfl
    obtain ⟨y, hy⟩ := (M.ιR x).nonempty
    exact ⟨y, hy, M.right_inv x y hy⟩

/-- `μ(ι_L x, x) = {0}`. -/
theorem image_ιL_add (x : T) : (fun y => y + x) '' (M.ιL x : Set T) = {0} := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩; exact M.left_inv x y hy
  · rintro rfl
    obtain ⟨y, hy⟩ := (M.ιL x).nonempty
    exact ⟨y, hy, M.left_inv x y hy⟩

/-- `ι_R(0) = {0}`. -/
theorem ιR_zero : (M.ιR 0 : Set T) = {0} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨?_, fun y hy => by simpa using M.right_inv 0 y hy⟩
  obtain ⟨y, hy⟩ := (M.ιR 0).nonempty
  have : y = 0 := by simpa using M.right_inv 0 y hy
  exact this ▸ hy

/-- `ι_L(0) = {0}`. -/
theorem ιL_zero : (M.ιL 0 : Set T) = {0} := by
  apply Set.eq_singleton_iff_unique_mem.mpr
  refine ⟨?_, fun y hy => by simpa using M.left_inv 0 y hy⟩
  obtain ⟨y, hy⟩ := (M.ιL 0).nonempty
  have : y = 0 := by simpa using M.left_inv 0 y hy
  exact this ▸ hy

/-- If the addition is associative, every chosen left inverse equals every chosen right
inverse, so all the inverse sets are one and the same singleton. -/
theorem left_eq_right_of_assoc (hassoc : ∀ a b c : T, a + b + c = a + (b + c))
    (x : T) : ∀ y ∈ (M.ιR x : Set T), ∀ z ∈ (M.ιL x : Set T), z = y := by
  intro y hy z hz
  calc z = z + 0 := (add_zero z).symm
    _ = z + (x + y) := by rw [M.right_inv x y hy]
    _ = z + x + y := (hassoc z x y).symm
    _ = 0 + y := by rw [M.left_inv x z hz]
    _ = y := zero_add y

/-- With associativity, `ι_R x` is a singleton. -/
theorem ιR_subsingleton_of_assoc (hassoc : ∀ a b c : T, a + b + c = a + (b + c)) (x : T) :
    (M.ιR x : Set T).Subsingleton := by
  intro y hy y' hy'
  obtain ⟨z, hz⟩ := (M.ιL x).nonempty
  exact (M.left_eq_right_of_assoc hassoc x y hy z hz).symm.trans
    (M.left_eq_right_of_assoc hassoc x y' hy' z hz)

/-- Lax morphisms: continuous unital magma maps sending chosen inverses into chosen
inverses. -/
structure LaxHom {T' : Type u} [MetricSpace T'] [AddZeroClass T']
    (M : RanInvertibleAddMagma T) (M' : RanInvertibleAddMagma T') where
  toContinuousMap : C(T, T')
  map_add : ∀ x y, toContinuousMap (x + y) = toContinuousMap x + toContinuousMap y
  map_zero : toContinuousMap 0 = 0
  mapsL : ∀ x, toContinuousMap '' (M.ιL x : Set T) ⊆ (M'.ιL (toContinuousMap x) : Set T')
  mapsR : ∀ x, toContinuousMap '' (M.ιR x : Set T) ⊆ (M'.ιR (toContinuousMap x) : Set T')

/-- A lax morphism is strict when the inclusions are equalities. -/
def LaxHom.IsStrict {T' : Type u} [MetricSpace T'] [AddZeroClass T']
    {M : RanInvertibleAddMagma T} {M' : RanInvertibleAddMagma T'} (f : LaxHom M M') : Prop :=
  (∀ x, f.toContinuousMap '' (M.ιL x : Set T) = (M'.ιL (f.toContinuousMap x) : Set T')) ∧
  (∀ x, f.toContinuousMap '' (M.ιR x : Set T) = (M'.ιR (f.toContinuousMap x) : Set T'))

/-- Identity morphism. -/
def LaxHom.id : LaxHom M M where
  toContinuousMap := ContinuousMap.id T
  map_add _ _ := rfl
  map_zero := rfl
  mapsL _ := by simp
  mapsR _ := by simp

/-- Composition of lax morphisms. -/
def LaxHom.comp {T' T'' : Type u} [MetricSpace T'] [AddZeroClass T'] [MetricSpace T'']
    [AddZeroClass T''] [PerfectSpace T''] {M : RanInvertibleAddMagma T} {M' : RanInvertibleAddMagma T'}
    {M'' : RanInvertibleAddMagma T''} (g : LaxHom M' M'') (f : LaxHom M M') :
    LaxHom M M'' where
  toContinuousMap := g.toContinuousMap.comp f.toContinuousMap
  map_add x y := by simp [f.map_add, g.map_add]
  map_zero := by simp [f.map_zero, g.map_zero]
  mapsL x := by
    rw [ContinuousMap.coe_comp, Set.image_comp]
    exact (Set.image_mono (f.mapsL x)).trans (g.mapsL _)
  mapsR x := by
    rw [ContinuousMap.coe_comp, Set.image_comp]
    exact (Set.image_mono (f.mapsR x)).trans (g.mapsR _)

end RanInvertibleAddMagma

/-! ### Semibimodules over a unital magma -/

/-- A left semimodule over a semiring `R` whose underlying addition is only a unital magma
(no associativity or commutativity assumed).
Mathlib's `Module` cannot be used because it requires an associative `AddCommMonoid`. -/
class MagmaLeftSemiModule (R M : Type*) [Semiring R] [AddZeroClass M] [SMul R M]:
    Prop where
  left_smul_add : ∀ (r : R) (x y : M), r • (x + y) = r • x + r • y
  add_left_smul : ∀ (r s : R) (x : M), (r + s) • x = r • x + s • x
  mul_left_smul : ∀ (r s : R) (x : M), (r * s) • x = r • s • x
  one_left_smul : ∀ x : M, (1 : R) • x = x
  zero_left_smul : ∀ x : M, (0 : R) • x = 0
  left_smul_zero : ∀ r : R, r • (0 : M) = 0

/-- A right semimodule over a semiring `S` whose underlying addition is only a unital magma
(no associativity or commutativity assumed).
Mathlib's `Module` cannot be used because it requires an associative `AddCommMonoid`. -/
class MagmaRightSemiModule (M S : Type*) [AddZeroClass M] [Semiring S] [SMul Sᵐᵒᵖ M]:
    Prop where
  right_smul_add : ∀ (x y : M) (r : S),
    MulOpposite.op  r • (x + y) = MulOpposite.op  r • x + MulOpposite.op r • y
  add_right_smul : ∀ (x : M) (r s : S),
    MulOpposite.op (r + s) • x = MulOpposite.op r • x + MulOpposite.op s • x
  mul_right_smul : ∀ (x : M) (r s : S),
    MulOpposite.op (r * s) • x = MulOpposite.op s • MulOpposite.op r • x
  one_right_smul : ∀ x : M, MulOpposite.op (1 : S) • x = x
  zero_right_smul : ∀ x : M, MulOpposite.op (0 : S) • x = 0
  right_smul_zero : ∀ r : S, MulOpposite.op r • (0 : M) = 0

class MagmaSemiBiModule (R M S : Type*) [Semiring R] [AddZeroClass M] [Semiring S]
  [SMul R M] [SMul Sᵐᵒᵖ M]
  extends MagmaLeftSemiModule R M, MagmaRightSemiModule M S where
  /-- `(r • x) • s = r • (x • s)`. -/
  smul_comm : ∀ (r : R) (x : M) (s : S), r • MulOpposite.op s • x = MulOpposite.op s • r • x

abbrev MagmaSemiBiModuleSingleSemiring (R M : Type*) [Semiring R] [AddZeroClass M]
  [SMul R M] [SMul Rᵐᵒᵖ M] := MagmaSemiBiModule R M R

end RanMagma
