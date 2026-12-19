module

public import RanMagma.NPod

/-!
# Pleccative numbers

The *pleccative line* is the infinite tripod: three rays (positive, negative, pleccative)
glued at `0`. It is the special case `ι = Fin 3` of the `N`-pod developed in
`RanMagma.NPod`: arm `0` is positive, arm `1` negative, arm `2` pleccative, and
`NPod.pt i s` is the number at distance `s` along arm `i`.

Addition is the cancellation rule: on one arm, add as usual; on two different arms, the
larger magnitude wins and keeps the difference. Every result about the `N`-pod applies to
`Plec` directly (instances included); this file restates the headline results in pleccative
terms.

## Main results

* `pleccative : RanInvertibleAddMagma Plec`: pleccatives are an example of the framework
  (Polish, ANR via Tietze, continuous unital addition, Ran-continuous inverses).
* `add_comm`, `diassociative`, `left_alternative`, `right_alternative`, `flexible`.
* `not_associative`: `(1 + (-1)) + |1 ≠ 1 + ((-1) + |1)`.
* `one_plec_five`, `not_add_right_injective`: `1|5 = |4 = -1|5`, so no division.
* `not_moufang₁` … `not_moufang₄`: all four Moufang identities fail.
* The `MagmaSemiBiModuleSingleSemiring R Plec` instances for `R = ℕ`, `ℚ≥0`, `ℝ≥0` are
  inherited from `NPod`.

## Not formalized here

* The tree metric and the `ℓ¹`-Lipschitz bound for the addition.
* That no continuous associative structure can have its unit at the branch point, and
  that inverses near `0` are never unique.
* That this addition is the unique one restricting to ordinary addition on each line.
-/

@[expose] public section

namespace Pleccative

open NPod RanMagma

/-- Pleccative numbers: the `3`-pod. -/
abbrev Plec := NPod (Fin 3)

/-- **Pleccative numbers** form a Polish ANR unital magma with Ran-continuous two-sided
inverses. -/
noncomputable def pleccative : RanInvertibleAddMagma Plec := NPod.ranInvertibleAddMagma

/-- `1` (positive), `-1` (negative) and `|1` (pleccative). -/
noncomputable def one : Plec := pt 0 1 zero_le_one
noncomputable def negOne : Plec := pt 1 1 zero_le_one
noncomputable def plecOne : Plec := pt 2 1 zero_le_one

theorem add_comm (x y : Plec) : x + y = y + x := NPod.add_comm' x y

theorem diassociative (x y : Plec) {a b c : Plec} (ha : Gen x y a) (hb : Gen x y b)
    (hc : Gen x y c) : a + b + c = a + (b + c) := NPod.diassociative x y ha hb hc

theorem left_alternative (x y : Plec) : x + x + y = x + (x + y) := NPod.left_alternative x y

theorem right_alternative (x y : Plec) : y + x + x = y + (x + x) :=
  NPod.right_alternative x y

theorem flexible (x y : Plec) : x + y + x = x + (y + x) := NPod.flexible x y

/-- `1 + (-1) = 0` and `-1 + |1 = 0`, but `(1 + (-1)) + |1 = |1 ≠ 1 = 1 + ((-1) + |1)`. -/
theorem not_associative : ¬ ∀ a b c : Plec, a + b + c = a + (b + c) :=
  not_associative_of_three (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

theorem not_associative_example : one + negOne + plecOne ≠ one + (negOne + plecOne) := by
  unfold one negOne plecOne
  rw [pt_add_pt_self (by decide), pt_add_pt_self (by decide), zero_add, add_zero]
  exact pt_ne_pt (by decide) _ _ one_ne_zero

/-- `1|5 = |4 = -1|5`. -/
theorem one_plec_five :
    (pt 0 1 zero_le_one + pt 2 5 (by norm_num) : Plec) = pt 2 4 (by norm_num) ∧
    (pt 1 1 zero_le_one + pt 2 5 (by norm_num) : Plec) = pt 2 4 (by norm_num) := by
  constructor <;>
  · rw [pt_add_pt_of_le' (by decide) (by norm_num : (0 : ℝ) ≤ 5) zero_le_one
      (by norm_num : (1 : ℝ) ≤ 5)]
    exact pt_congr 2 (by norm_num) _ _

/-- No cancellation, so no division. -/
theorem not_add_right_injective :
    ¬ Function.Injective (fun x : Plec => x + pt 2 5 (by norm_num)) :=
  NPod.not_add_right_injective (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

theorem not_moufang₁ : ¬ ∀ x y z : Plec, z + (x + (z + y)) = z + x + z + y :=
  NPod.not_moufang₁ (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

theorem not_moufang₂ : ¬ ∀ x y z : Plec, x + (z + (y + z)) = x + z + y + z :=
  NPod.not_moufang₂ (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

theorem not_moufang₃ : ¬ ∀ x y z : Plec, z + x + (y + z) = z + (x + y) + z :=
  NPod.not_moufang₃ (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

theorem not_moufang₄ : ¬ ∀ x y z : Plec, z + x + (y + z) = z + (x + y + z) :=
  NPod.not_moufang₄ (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)

/-- The scalar structures are inherited from the `N`-pod. -/
example : MagmaSemiBiModuleSingleSemiring ℕ Plec := inferInstance
example : MagmaSemiBiModuleSingleSemiring NNRat Plec := inferInstance
example : MagmaSemiBiModuleSingleSemiring NNReal Plec := inferInstance
example : PolishSpace Plec := inferInstance

end Pleccative
