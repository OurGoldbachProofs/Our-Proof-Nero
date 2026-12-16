import Q473Plus.WordGeometric
import Q473Plus.Elliptic.AdelicEnds
import Q473Plus.WordOpenRange
import Q473Plus.Elliptic.ResidualBlocks
namespace Q473Plus
open Surface
open Q473.Division Q473.ModelBridge Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

theorem word_fields_symplectic (analytic : Q473.ModelBridge.GeometricUniformisation) {w : ℕ → ℕ} {q r u : ℕ}
    (bits : ∀ i, w i ≤ 1) (period : ∀ i, w (i + q) = w i) (hq : 0 < q)
    (cop : Nat.Coprime u n) (hu : 0 < u) (hun : u < n) (hr : r % n = u)
    (frac : block w 0 q * n = (2 ^ q - 1) * u) (large : 30*n ≤ r)


    (quotients : HasFiniteQuotients)
    (A : AbelianVariety K) (dim : A.dim = n) (poincare : PoincareDecomposition)
    {F : ℕ → Type*} [∀ i, Group (F i)] [∀ i, TopologicalSpace (F i)]
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ i, F i)
    (contρ : Continuous ρ) (sur : Function.Surjective ρ)
    (places : ∀ (l : ℕ) [Fact l.Prime], ∃ (C : LayerCoordinates l (Fin (2*n)) A.Points)
      (b : F l →* blockGSp ℤ_[l] n), Function.Surjective b ∧ Continuous b ∧
        ((wordEmbed ℤ_[l] n).comp b).comp ((Pi.evalMonoidHom F l).comp ρ) =
          LayerCoordinates.representation (Gal K) C)
    (external : uniformMatrixExponential p n (weightOperator p n)) :
    ∃ E : IntermediateField K (AlgebraicClosure K), FiniteDimensional K E ∧
      ∀ [NumberField ↥E], ∃ (P : PullbackModel A (baseSpecMap E))
        (B : AbelianVariety ↥E) (f : GroundMap P.variety B),
      P.variety.dim = n ∧ B.dim = n ∧ Nonempty (↥(geometricEndRing B) ≃+* ℤ) ∧ (∃ Q : PullbackModel B (geometricSpec ↥E).hom, SimpleOverClosure Q.variety) ∧ Finite f.pts.ker ∧ (∃ a ≤ 2*n, Nat.card f.pts.ker = p^a) ∧
      Function.Surjective f.pts ∧ (∃ t : GroundMap B P.variety, ∀ y, f.pts (t.pts y) = p • y) ∧
      ∀ h, Nat.card (B.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h - (2*n-2) + w h) ∧
        Nat.card (P.variety.fieldTorsion (solvableLayer ↥E h)) = p ^ (2*r*2^h) := by
  obtain ⟨odd,hn⟩ := denominator hq hu hun cop frac
  have cr : Nat.Coprime r n := by
    change Nat.gcd r n = 1
    rw [Nat.gcd_comm,Nat.gcd_rec n r,hr]
    exact cop
  obtain ⟨C,b,s,c,compat⟩ := places p
  obtain ⟨U,f,op,blocks,lower,upper⟩ := symplectic_word_group external hn odd cr large
  obtain ⟨V,ov,images⟩ := word_open_range b s c U op
  obtain ⟨a,d,ha⟩ := blockForm_pair ℤ_[p] n (by omega)
  refine word_fields_full_image analytic bits period hq cop hu hun hr frac (by omega)
    quotients A dim poincare C ρ contρ sur ((wordEmbed ℤ_[p] n).comp b) compat
    (blockForm ℤ_[p] n) (blockForm_alt ℤ_[p] n) a d ha ?_ ?_ V ov
    ((blockVector ℤ_[p] n).toAddEquiv.trans (wordPair ℤ_[p] n))
    (wordProject ℤ_[p] n) (wordAction ℤ_[p] n) (wordAction_continuous ℤ_[p] n)
    (wordAction_compat ℤ_[p] n) (fun Z => (f Z).val.val)
    (weightOperator p n) (weightOperator_continuous p n) (weightOperator_injective p n)
    (weightOperator_small p n) ?_ ?_ ?_
  · intro e he
    obtain ⟨z,hz⟩ := blockForm_full ℤ_[p] n e he
    obtain ⟨y,rfl⟩ := s z
    exact ⟨y,hz⟩
  · intro l hl _
    obtain ⟨D,b',sb,_,eq⟩ := places l
    exact Elliptic.wordResidual_blocks A ρ D b' sb eq
  · intro h Z hz
    obtain ⟨M,N,hM,hN,eq⟩ := blocks h Z hz
    refine ⟨M,N,hM,hN,?_⟩
    rw [eq]
    exact wordAction_blocks ℤ_[p] n M N
  · intro h Z hz
    rw [images h]
    exact word_closed_matrix (lower h Z hz)
  · intro h x hx
    have mem := Set.mem_image_of_mem (fun u : V.map ((wordEmbed ℤ_[p] n).comp b) =>
      wordProject ℤ_[p] n u.val) hx
    rw [images h] at mem
    obtain ⟨y,hy,ey⟩ := mem
    obtain ⟨Z,hZ,he⟩ := upper h y hy
    refine ⟨Z,hZ,fun v => ?_⟩
    obtain ⟨u,hu'⟩ := he ((wordPair ℤ_[p] n).symm v)
    refine ⟨wordPair ℤ_[p] n u,?_⟩
    change y.val.val.val = wordProject ℤ_[p] n x.val at ey
    rw [← ey,wordAction,wordAction,← map_sub,hu',map_nsmul]
end Q473Plus
