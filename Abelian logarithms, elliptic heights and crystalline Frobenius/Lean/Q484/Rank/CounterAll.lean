import Q484.Rank.Counter
import Q484.Rank.CounterBasis
import Q484.Rank.CounterPoints

namespace Q484.Rank
open WeierstrassCurve MvPolynomial
noncomputable section

def counterCurve : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, -25, 0⟩

theorem counter_smooth : counterCurve.Nonsingular (25/4) (75/8) := by
  norm_num [Affine.nonsingular_iff, Affine.equation_iff, counterCurve]

def counterP : counterCurve.Point := .some _ _ counter_smooth

/-- Nagell–Lutz, integrality part, on the fixed integral short model. -/
def CounterNagellLutz : Prop :=
  ∀ (x y : ℚ) (h : counterCurve.Nonsingular x y) (n : ℤ), n ≠ 0 →
    n • (Affine.Point.some x y h : counterCurve.Point) = 0 → ∃ m : ℤ, (m : ℚ) = x

theorem counterP_infinite (nl : CounterNagellLutz) (n : ℤ)
    (h : n • counterP = 0) : n = 0 := by
  by_contra hn
  exact counter_point_nonintegral.1 (nl _ _ counter_smooth n hn h)

abbrev CounterPoly := MvPolynomial (Fin 2) ℚ
def counterVar (i : Fin 2) := algebraMap CounterPoly (FractionRing CounterPoly) (X i)

theorem counter_fraction_rank : (counterMatrix (counterVar 0) (counterVar 1)).rank = 2 := by
  have hd : (counterMatrix (counterVar 0) (counterVar 1)).det ≠ 0 := by
    rw [counter_det]
    intro h
    have he : -(X 0 : CounterPoly)^2 - X 1 ^ 2 = 0 := by
      apply IsFractionRing.injective CounterPoly (FractionRing CounterPoly)
      rw [map_sub, map_neg, map_pow, map_pow, map_zero]
      exact h
    have hz := congrArg (aeval ![(1 : ℚ), 0]) he
    norm_num at hz
  simpa using Matrix.rank_of_det_ne_zero hd

variable {G : Type*} [AddCommGroup G]

theorem counter_all_primes (nl : CounterNagellLutz)
    (base : counterCurve.Point →+ G) (hb : Function.Injective base)
    (J : G →+ G) (hj : ∀ z, J (J z) = -z)
    (K : Nat.Primes → Type*) [∀ p, Field (K p)] [∀ p, CharZero (K p)]
    (i : ∀ p, K p) (hi : ∀ p, i p ^ 2 = -1)
    (log : ∀ p, G →+ K p) (hlog : ∀ p z, log p (J z) = i p * log p z)
    (U : Nat.Primes → AddSubgroup G) [∀ p, (U p).FiniteIndex]
    (hinj : ∀ p, Set.InjOn (log p) (U p : Set G)) :
    ∃ P : G, P = base counterP ∧
      (∀ a b : ℤ, a • (P, J P) + b • (J P, -P) = 0 → a = 0 ∧ b = 0) ∧
      ∀ p, let u := log p P
           let v := log p (J P)
           (counterMatrix u v).rank = 1 ∧ LinearIndependent ℚ ![u,v] ∧
           Submodule.span ℚ (Set.range fun j : Fin 2 × Fin 2 =>
             counterMatrix u v j.1 j.2) = Submodule.span ℚ (Set.range ![u,v]) ∧
           (counterMatrix (counterVar 0) (counterVar 1)).rank = 2 := by
  let P := base counterP
  have hinf (n : ℤ) (h : n • P = 0) : n = 0 := by
    apply counterP_infinite nl n
    apply hb
    rw [map_zsmul, map_zero]
    exact h
  refine ⟨P, rfl, fun a b h => counter_point_independence P J (hj P) hinf a b
    (congrArg Prod.fst h), ?_⟩
  intro p
  have hu : log p P ≠ 0 := by
    intro hz
    obtain ⟨n, hn, _, hmem⟩ := AddSubgroup.exists_nsmul_mem_of_index_ne_zero
      (AddSubgroup.index_ne_zero (H := U p)) P
    have he : n • P = 0 := hinj p hmem (U p).zero_mem (by rw [map_nsmul, hz, smul_zero, map_zero])
    exact (Int.ofNat_ne_zero.mpr hn.ne') (hinf n (by simpa using he))
  dsimp only
  rw [hlog]
  exact ⟨counter_rank_one hu (hi p), counter_linearIndependent hu (hi p),
    counter_span _ _, counter_fraction_rank⟩

end
end Q484.Rank
