import Q484.Local.DiscSubstitution
import Q484.Mixed.ReceiveEquiv
import Q484.Mixed.ParameterClosure

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Local
open Q484.Mixed Q484.Geometry Q484.Division NumberField IsDedekindDomain MvPolynomial

variable {K F L : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra K F] [NontriviallyNormedField L] [CompleteSpace L] [Algebra K L]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (w : ↥(primesOverFinset place (𝓞 F))) (σ : F →ₐ[K] L)
    (hn : ‖(p : L)‖ = (p : ℝ)⁻¹)
    (hc : ∀ a : F, ‖σ a‖ ≤ 1 → (vPrime (NeZero.ne place) w).valuation F a ≤ 1)
    {n : ℕ}

include hn hc in
theorem discParameterDescent (v : Fin n → L) (hv : ∀ i, v i ∈ closureField σ) :
    ∃ φ : receiveField F p place w →+* L, Isometry φ ∧
      (∀ a, φ (algebraMap F (receiveField F p place w) a) = σ a) ∧
      ∃ x : Fin n → receiveField F p place w, φ ∘ x = v ∧
        φ ∘ discParameter x = discParameter v := by
  obtain ⟨e,he,ha⟩ := receiveEquiv p place w σ hn hc
  let φ := (closureField σ).val.toRingHom.comp e.toRingHom
  let x := fun i => e.symm ⟨v i,hv i⟩
  have hx (i) : φ (x i) = v i := by
    change (closureField σ).val (e (e.symm ⟨v i,hv i⟩)) = v i
    rw [e.apply_symm_apply]
    rfl
  refine ⟨φ,(closureField_isometry σ).comp he,?_,x,funext hx,?_⟩
  · intro a
    change (closureField σ).val (e _) = _
    rw [ha]
    rfl
  · funext i
    rcases i with i | ⟨i,j⟩
    · exact hx i
    · by_cases hij : i = j <;> simp [discParameter, hij]

variable [CharZero L] {A : AbelianVariety K} (E : VectorExtension A)
    (params : E.parameters (Fin n)) (log : E.points →+ (Fin n → L))
    (hlog : E.normalizedLog p params log) (R : E.points)

include hn hc hlog in
theorem discLogDescent :
    ∃ φ : receiveField F p place w →+* L, Isometry φ ∧
      (∀ a, φ (algebraMap F (receiveField F p place w) a) = σ a) ∧
      ∃ x : Fin n → receiveField F p place w, φ ∘ x = log R ∧
        φ ∘ discParameter x = discParameter (log R) :=
  discParameterDescent p place w σ hn hc (log R)
    (normalizedLog_mem_closureField E p params log hlog σ R)

include hc hlog in
theorem discLogDescentPadic [NormedAlgebra ℚ_[p] L] :
    ∃ φ : receiveField F p place w →+* L, Isometry φ ∧
      (∀ a, φ (algebraMap F (receiveField F p place w) a) = σ a) ∧
      ∃ x : Fin n → receiveField F p place w, φ ∘ x = log R ∧
        φ ∘ discParameter x = discParameter (log R) := by
  have hp : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap', Padic.norm_p]
  exact discLogDescent p place w σ hp hc E params log hlog R

theorem discParameterNorm {V : Type}
    (φ : receiveField F p place w →+* L) (hi : Isometry φ)
    (hφ : ∀ a, φ (algebraMap F (receiveField F p place w) a) = σ a)
    {x : V → receiveField F p place w} {v : V → L} (hx : φ ∘ x = v)
    (b : F) (P : MvPolynomial V F) :
    ‖algebraMap F (receiveField F p place w) b -
      eval x (MvPolynomial.map (algebraMap F (receiveField F p place w)) P)‖ =
      ‖σ b - eval v (MvPolynomial.map σ.toRingHom P)‖ := by
  have hmap : φ.comp (algebraMap F (receiveField F p place w)) = σ.toRingHom :=
    RingHom.ext hφ
  have he : φ (eval x (MvPolynomial.map (algebraMap F (receiveField F p place w)) P)) =
      eval v (MvPolynomial.map σ.toRingHom P) := by
    rw [MvPolynomial.eval_map, MvPolynomial.eval_map, MvPolynomial.eval₂_comp_left, hmap]
    exact congrArg (fun y => eval₂ σ.toRingHom y P) hx
  rw [← dist_eq_norm, ← hi.dist_eq, hφ, he, dist_eq_norm]

end Q484.Local
