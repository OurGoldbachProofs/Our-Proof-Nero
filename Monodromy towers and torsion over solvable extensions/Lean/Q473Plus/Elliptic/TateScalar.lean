import Q473Plus.TateReduction
import Q473Plus.Elliptic.PlaneScalar

namespace Q473Plus.Elliptic
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.ModelBridge Matrix
variable {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
  {N : Type} [Fintype N] [DecidableEq N]

theorem scalar_on_division (A : AbelianVariety K) (C : LayerCoordinates p N A.Points)
    (r : ↥(geometricEndRing A)) (a : ℤ_[p])
    (ha : ∀ x, integralMap C C r.val x = a • x)
    (k : ℕ) (hk : 0 < k) (x : killedBy A.Points p k) :
    r.val x.val = (PadicInt.toZModPow k a).val • x.val := by
  have hm : tateMatrix C C r.val = a • 1 := by
    unfold tateMatrix
    rw [show integralMap C C r.val = a • LinearMap.id from LinearMap.ext ha,
      map_smul,LinearMap.toMatrix'_id]
  have ht := tateMatrix_reduce C C r.val k hk x
  rw [hm] at ht
  have eq : ((a • (1 : Matrix N N ℤ_[p])).map (PadicInt.toZModPow k)) =
      (PadicInt.toZModPow k a) • (1 : Matrix N N (ZMod (p^k))) := by
    apply Matrix.ext
    intro i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  rw [eq,smul_mulVec,one_mulVec] at ht
  have h : mapKilled r.val p k x = (PadicInt.toZModPow k a).val • x := by
    apply (C.coord k hk).injective
    rw [map_nsmul,← ht,← Nat.cast_smul_eq_nsmul (R := ZMod (p^k)),ZMod.natCast_zmod_val]
  exact congrArg (fun y : killedBy A.Points p k => y.val) h

theorem integral_of_tate_scalar (analytic : GeometricUniformisation)
    (A : AbelianVariety K) (hd : 0 < A.dim) (C : LayerCoordinates p N A.Points)
    (r : ↥(geometricEndRing A)) (a : ℤ_[p])
    (ha : ∀ x, integralMap C C r.val x = a • x) : ∃ z : ℤ, r = z := by
  obtain ⟨i,e,M,inj,action⟩ := faithful_matrix_action
    (((analytic_from_geometric_uniformisation analytic).1 K).1 A).integral
  have red (k : ℕ) (hk : 0 < k) :
      (M r).map (Int.castRingHom (ZMod (p^k))) =
        (PadicInt.toZModPow k a) • (1 : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) (ZMod (p^k))) := by
    have hp := pow_pos (Fact.out : p.Prime).pos k
    apply Matrix.ext_of_mulVec_single
    intro j
    obtain ⟨x,hx⟩ := (A.divisionEquiv i e (p^k) hp).surjective
      (Pi.single j (1 : ZMod (p^k)))
    rw [← hx,smul_mulVec,one_mulVec]
    let y := (PadicInt.toZModPow k a).val • x
    have he : y.val = r.val x.val := (scalar_on_division A C r a ha k hk x).symm
    rw [A.divisionEquiv_matrix i e (M r) _ hp x y (by rw [he]; exact action r x.val)]
    unfold y
    rw [map_nsmul,← Nat.cast_smul_eq_nsmul (R := ZMod (p^k)),ZMod.natCast_zmod_val]
  let j : Fin (2*A.dim) := ⟨0,by omega⟩
  have entry (b c : Fin (2*A.dim)) :
      (M r b c : ℤ_[p]) = if b = c then a else 0 := by
    apply padic_ext_positive
    intro k hk
    have h := congrArg (fun m : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) (ZMod (p^k)) => m b c) (red k hk)
    split <;> rename_i he <;> simpa [Matrix.one_apply,he] using h
  have diag : (M r j j : ℤ_[p]) = a := by simpa using entry j j
  refine ⟨M r j j,inj ?_⟩
  rw [map_intCast,show (↑(M r j j) : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ) = (M r j j) • (1 : Matrix (Fin (2*A.dim)) (Fin (2*A.dim)) ℤ) by rw [zsmul_eq_mul,mul_one]]
  apply Matrix.ext
  intro b c
  apply Int.cast_injective (α := ℤ_[p])
  rw [entry]
  by_cases h : b = c <;> simp [Matrix.one_apply,diag,h]

end Q473Plus.Elliptic

