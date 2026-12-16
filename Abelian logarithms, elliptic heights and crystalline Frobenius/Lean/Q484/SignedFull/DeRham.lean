import Q484.SignedFull.Direction
import Q484.SignedFull.Companion

namespace Q484.Signed
open PowerSeries Module
open scoped Matrix

noncomputable def correctDeRham {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (e : V ≃ₗ[L] (Fin 2 → L)) (p a : L) (v : Fin 2 → L) : V :=
  e.symm (((1 - !![0, -(1 / p); 1, a / p])^2)⁻¹ *ᵥ v)

theorem correctDeRham_spec {L V : Type*} [Field L] [AddCommGroup V] [Module L V]
    (p a : L) (hp : p ≠ 0) (hd : p + 1 - a ≠ 0)
    (φ : Module.End L V) (ω : V) (e : V ≃ₗ[L] (Fin 2 → L))
    (hω : e ω = ![1,0]) (hφ : e (φ ω) = ![0,1])
    (hrel : φ (φ ω) = (a/p) • φ ω - (1/p) • ω)
    (v : Fin 2 → L) :
    e (((1 - φ)^2 : Module.End L V) (correctDeRham e p a v)) = v := by
  let F : Matrix (Fin 2) (Fin 2) L := !![0, -(1 / p); 1, a / p]
  have hd' : (1 - F).det = (p + 1 - a)/p := by
    simp [F, Matrix.det_fin_two]
    field_simp
    ring
  have hu : IsUnit (((1 - F)^2).det) := by
    rw [Matrix.det_pow, hd']
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero hd hp))
  rw [companionSquare p a φ ω e hω hφ hrel, correctDeRham, LinearEquiv.apply_symm_apply]
  change (1-F)^2 *ᵥ (((1-F)^2)⁻¹ *ᵥ v) = v
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

set_option maxHeartbeats 2100000 in
theorem signed_direction_deRham {K L E κ ι R W : Type*} [AddCommGroup W]
    [Field K] [Field L] [Module L W] [CharZero L] [Algebra K L] [CommRing R]
    [AddCommGroup E] [Module ℚ E] [FiniteDimensional ℚ E]
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    (Q : E →ₗ[ℚ] L) (B : E →ₗ[ℚ] E →ₗ[ℚ] L) (hs : ∀ x y, B x y = B y x)
    (b : Basis (Fin (finrank ℚ E)) ℚ E) (hi : AlgebraicIndependent ℚ (directionEntries Q B hs b))
    {U : Submodule ℚ E} (c : Basis κ ℚ U) (d : Basis ι ℚ (⊤ : Submodule ℚ E))
    (hE : (⊤ : Submodule ℚ E) ≠ ⊥)
    (q : ι → L) (H : Sym2 ι → L)
    (hq : ∀ i, q i = Q (d i)) (hH : ∀ i j, H s(i,j) = B (d i) (d j))
    (α β l m : K) (x y : L) (hl : l ≠ 0) (hm : m ≠ 0)
    (h0 : x + y * algebraMap K L α =
      (algebraMap K L l • (Matrix.of fun i j => H s(i,j))).det / (algebraMap K L m)^2)
    (h1 : x + y * (algebraMap K L α - algebraMap K L β) =
      (algebraMap K L l • ((Matrix.of fun i j => H s(i,j)) +
        Matrix.vecMulVec q q)).det / (algebraMap K L m)^2)
    (p a : L) (roots : Fin 2 → L) (hp : p ≠ 0) (hd : p + 1 - a ≠ 0)
    (h : ∀ j, roots j ^ 2 - a * roots j + p = 0) (hne : roots 0 ≠ roots 1)
    (V z Z : Fin 2 → PowerSeries L) {den num : PowerSeries L} {δ : L}
    (hh : den ≠ 0)
    (arith : ∀ j, acRootSeries (fun i => (roots i)⁻¹) V j * den = z j * num)
    (recip : ∀ j, z j = C δ * acRootSeries (fun i => (roots i)⁻¹) Z j)
    (φ : R →+* L) (u : Rˣ) (factor : L) (hfactor : factor ≠ 0)
    (low : ∀ k < Fintype.card ι, signedRowCoeff k V = 0)
    (F : Module.End L W) (ω η reg : W) (e dω : W ≃ₗ[L] (Fin 2 → L))
    (hω : e ω = ![1,0]) (hF : e (F ω) = ![0,1])
    (hrel : F (F ω) = (a/p) • F ω - (1/p) • ω)
    (hdω : dω ω = ![1,0]) (hdη : dω η = ![0,1])
    (hchange : F ω = algebraMap K L α • ω + algebraMap K L β • η)
    (hreg : e reg = ![x,y])
    (ac : signedRowCoeff (Fintype.card ι) V =
      e ((φ (u : R) * factor) • (((1-F)^2 : Module.End L W) reg))) :
    ∃ n : ℕ, (∀ k < n, signedRowCoeff k Z = 0) ∧ signedRowCoeff n Z ≠ 0 ∧
      let w := correctDeRham e p a (signedRowCoeff n Z)
      e (((1-F)^2 : Module.End L W) w) = signedRowCoeff n Z ∧
      let corrected := fun i : Bool => if i then -(dω w 1) else dω w 0
      (∃ t : L, t ≠ 0 ∧ corrected = t • basisPR Q B d) ∧
      ((∃ t : L, t ≠ 0 ∧ ∀ i, basisPR Q B c i = t * corrected i) ↔ U = ⊤) := by
  rw [map_smul, companionSquare p a F ω e hω hF hrel, hreg] at ac
  obtain ⟨n,lo,hn,dir⟩ := signed_direction_coordinates Q B hs b hi c d hE q H hq hH
    α β l m x y hl hm h0 h1 p a roots hp hd h hne V z Z hh arith recip φ u factor hfactor low ac
  refine ⟨n,lo,hn,correctDeRham_spec p a hp hd F ω e hω hF hrel _,?_⟩
  let w := correctDeRham e p a (signedRowCoeff n Z)
  have heq : (fun i : Bool => if i then -(dω w 1) else dω w 0) =
      correctedPR p a (algebraMap K L α) (algebraMap K L β) (signedRowCoeff n Z) := by
    funext i
    have he := companionMarked _ _ F ω η e dω hω hF hdω hdη hchange w i
    simpa only [w, correctDeRham, LinearEquiv.apply_symm_apply, correctedPR] using he
  rw [← heq] at dir
  exact dir

#print axioms signed_direction_deRham
end Q484.Signed
