import Q484.Curve.ModelBaseObject
import Q484.Curve.ModelMapEquivariant
import Q484.Geometry.SectionExtension
import Q484.Geometry.Statement
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section

variable {k F K : Type} [Field k] [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
    [NontriviallyNormedField K] [CharZero K] [Algebra F K] {n : ℕ}
    (B : AbelianVariety k)
local notation "AV" => modelBaseObject B F
local notation "ee" => modelBaseIso B F
local notation "pr" => pullback.fst B.variety.hom (fieldSpecMap k F)

def stollBaseChart (U : B.variety.left.Opens)
    (h : pointSupport (AV).variety (AV).origin ∈ (pr) ⁻¹ᵁ U)
    (s : Fin n → Γ(B.variety.left,U)) : (AV).parameters (Fin n) where
  U := (pr) ⁻¹ᵁ U
  he := h
  coord i := (pr).app U (s i)

private theorem stoll_value_galois (U : B.variety.left.Opens) (s : Γ(B.variety.left,U))
    (σ : F ≃ₐ[k] F) (x : B.pointsOver F)
    (h : x.toMul.left (⊥ : PrimeSpectrum F) ∈ U)
    (h' : (σ • x).toMul.left (⊥ : PrimeSpectrum F) ∈ U) :
    sectionValue U s (σ • x).toMul.left h' = σ (sectionValue U s x.toMul.left h) := by
  letI : Algebra F F := σ.toRingEquiv.toRingHom.toAlgebra
  exact sectionValue_fieldSpecMap (K := F) (L := F) U s x.toMul.left h' h

theorem stoll_log_twist (U : B.variety.left.Opens)
    (h : pointSupport (AV).variety (AV).origin ∈ (pr) ⁻¹ᵁ U)
    (s : Fin n → Γ(B.variety.left,U)) (p : ℕ) (L : (AV).points →+ (Fin n → K))
    (hn : (AV).normalizedLog p (stollBaseChart B U h s) L) :
    letI := modelAction AV B ee
    ∀ σ : F ≃ₐ[k] F, ∃ (_ : Algebra F K) (N : (AV).points →+ (Fin n → K))
        (T : (Fin n → K) →ₗ[K] (Fin n → K)),
        (AV).normalizedLog p (stollBaseChart B U h s) N ∧ ∀ a, L (σ • a) = T (N a) := by
  letI := modelAction AV B ee
  intro σ
  let b := modelPointEquiv AV B ee
  let twist : (AV).points →+ (AV).points :=
    { toFun := fun x => σ • x
      map_zero' := smul_zero σ
      map_add' := smul_add σ }
  let emb := algebraMap F K
  let D := stollBaseChart B U h s
  let val := (AV).parameterValues (L := K) D
  have hn' : ∀ x, ParameterLimit (K := K) p val (twist x) ((L.comp twist) x) := fun x => hn (twist x)
  let alg : Algebra F K := (emb.comp σ.toRingEquiv.toRingHom).toAlgebra
  have eq : ∀ x, (letI := alg; (AV).parameterValues (L := K) D x) = val (twist x) := by
    intro x
    have dom : pointSupport (AV).variety (twist x).toMul ∈ D.U ↔
        pointSupport (AV).variety x.toMul ∈ D.U := by
      change (b (σ • x)).toMul.left (⊥ : PrimeSpectrum F) ∈ U ↔
        (b x).toMul.left (⊥ : PrimeSpectrum F) ∈ U
      unfold b
      rw [modelPointEquiv_smul AV B ee]
      change (modelPointEquiv AV B ee x).toMul.left ((galoisArrow σ).left (⊥ : PrimeSpectrum F)) ∈ U ↔ _
      rw [show (galoisArrow σ).left (⊥ : PrimeSpectrum F) = (⊥ : PrimeSpectrum F) from Subsingleton.elim (α := PrimeSpectrum F) _ _]
    unfold val AbelianVariety.parameterValues
    by_cases hx : pointSupport (AV).variety x.toMul ∈ D.U
    · rw [dif_pos hx,dif_pos (dom.mpr hx)]
      funext i
      have he : b (twist x) = σ • b x := modelPointEquiv_smul AV B ee σ x
      have hy : (b (twist x)).toMul.left (⊥ : PrimeSpectrum F) ∈ U := dom.mpr hx
      have hg : sectionValue U (s i) (b (twist x)).toMul.left hy =
          σ (sectionValue U (s i) (b x).toMul.left hx) := by
        revert hy
        rw [he]
        exact fun h' => stoll_value_galois B U (s i) σ (b x) hx h'
      exact congrArg emb hg.symm
    · rw [dif_neg hx,dif_neg (dom.not.mpr hx)]
  refine ⟨alg,L.comp twist,LinearMap.id,?_,fun _ => rfl⟩
  intro x
  obtain ⟨a,ha,lim⟩ := hn' x
  refine ⟨a,ha,?_⟩
  intro m hm
  change Filter.Tendsto (fun i : ℕ => ((p : K)^i)⁻¹ • (letI := alg; (AV).parameterValues (L := K) D ((p^i) • ((m*a) • x)))) _ _
  simp only [eq,map_nsmul]
  exact lim m hm

end
end Q484.Curve

