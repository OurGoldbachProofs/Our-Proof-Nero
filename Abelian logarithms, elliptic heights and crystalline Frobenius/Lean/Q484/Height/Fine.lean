import Q484.Height.Regulator
import Q484.Height.Root

namespace Q484.Height
open MvPolynomial

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- Lines 2354–2366. The ordered representatives of an unordered pair
are the indices in the marked formula. The coefficient is b₂/12. -/
theorem fine_joint (q t : ι → L) (g h : Sym2 ι → L)
    (i j : Sym2 ι → ι) (b : K)
    (formula : ∀ z, h z = g z - t (i z) * q (j z) -
      algebraMap K L b * q (i z) * q (j z))
    (marked : AlgebraicIndependent K (Sum.elim (Sum.elim q t) g)) :
    AlgebraicIndependent K (Sum.elim q h) := by
  let p : Sym2 ι → MvPolynomial (ι ⊕ ι) K := fun z =>
    X (Sum.inr (i z)) * X (Sum.inl (j z)) +
      C b * X (Sum.inl (i z)) * X (Sum.inl (j z))
  have e : (fun z => g z - aeval (Sum.elim q t) (p z)) = h := by
    funext z
    simp [p, formula z, sub_add_eq_sub_sub]
  have all := jointTranslate (Sum.elim q t) g p marked
  rw [e] at all
  let f : ι ⊕ Sym2 ι → (ι ⊕ ι) ⊕ Sym2 ι :=
    Sum.elim (fun x => Sum.inl (Sum.inl x)) Sum.inr
  have hf : Function.Injective f := by
    rintro (a | a) (b' | b') <;> simp [f]
  have eq : (Sum.elim (Sum.elim q t) h) ∘ f = Sum.elim q h := by
    funext z
    cases z <;> rfl
  rw [← eq]
  exact all.comp f hf

/-- Lines 2405–2428. Every parameter giving a singular form equals
the exhibited transcendental parameter. -/
theorem fine_exception [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (q : ι → L) (h : Sym2 ι → L)
    (hi : AlgebraicIndependent K (Sum.elim q h)) :
    ∃ c : L, Transcendental K c ∧ ∀ d : L,
      ((Matrix.of fun i j => h s(i,j)) + d • Matrix.vecMulVec q q).det = 0 ↔ d = c := by
  let B := Matrix.of fun i j => h s(i,j)
  let b := dotProduct q (B.adjugate.mulVec q)
  have pair := regulator_independent K q h hi
  obtain ⟨c, ⟨hc, ht⟩, _⟩ := pencil_unique B.det b pair
  have hb : b ≠ 0 := by
    have ht' : Transcendental K b := pair.transcendental true
    intro hz
    rw [hz] at ht'
    exact ht' (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic
  refine ⟨c, ht, fun d => ?_⟩
  rw [pencil_det]
  constructor
  · intro hd
    exact mul_right_cancel₀ hb (add_left_cancel (hd.trans hc.symm))
  · rintro rfl
    exact hc

end Q484.Height
