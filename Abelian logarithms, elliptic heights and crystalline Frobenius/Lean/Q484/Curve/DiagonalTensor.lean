import Q484.Curve.DiagonalGenerator

namespace Q484.Curve
open scoped TensorProduct
noncomputable section
variable (F K : Type) [Field F] [Field K] [Algebra F K]

def diagonalMultiply : K ⊗[F] K →ₐ[F] K :=
  Algebra.TensorProduct.lift (AlgHom.id F K) (AlgHom.id F K) (fun _ _ => Commute.all _ _)

def diagonalIdeal : Ideal (K ⊗[F] K) := RingHom.ker (diagonalMultiply F K).toRingHom

instance : (diagonalIdeal F K).IsPrime := by
  constructor
  · intro h
    have hm : (1 : K ⊗[F] K) ∈ diagonalIdeal F K := by rw [h]; trivial
    change diagonalMultiply F K 1 = 0 at hm
    exact one_ne_zero ((map_one (diagonalMultiply F K)).symm.trans hm)
  · intro a b hab
    change diagonalMultiply F K (a*b) = 0 at hab
    rw [map_mul] at hab
    exact mul_eq_zero.mp hab

theorem diagonalIdeal_span : diagonalIdeal F K = Ideal.span
    (Set.range fun x : K => (1 : K) ⊗ₜ[F] x - x ⊗ₜ[F] (1 : K)) := by
  let I := Ideal.span (Set.range fun x : K => (1 : K) ⊗ₜ[F] x - x ⊗ₜ[F] (1 : K))
  let l : K →ₐ[F] K ⊗[F] K := Algebra.TensorProduct.includeLeft
  have h (a : K ⊗[F] K) : a - l (diagonalMultiply F K a) ∈ I := by
    induction a using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add,map_add,add_sub_add_comm]
      exact I.add_mem ha hb
    | tmul x y =>
      have hm : (1 : K) ⊗ₜ[F] y - y ⊗ₜ[F] (1 : K) ∈ I := Ideal.subset_span (Set.mem_range_self y)
      simpa [l,diagonalMultiply,mul_sub,Algebra.TensorProduct.tmul_mul_tmul] using
        I.mul_mem_left (x ⊗ₜ[F] (1 : K)) hm
  apply le_antisymm
  · intro a ha
    change diagonalMultiply F K a = 0 at ha
    simpa only [ha,map_zero,sub_zero] using h a
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change diagonalMultiply F K _ = 0
    simp [diagonalMultiply]

variable (B : Type) [CommRing B] [Algebra (K ⊗[F] K) B] [Algebra K B]
    [Algebra F B] [IsScalarTower F K B] [IsScalarTower K (K ⊗[F] K) B]
    [IsScalarTower F (K ⊗[F] K) B]

def diagonalRight : K →ₐ[F] B :=
  (IsScalarTower.toAlgHom F (K ⊗[F] K) B).comp Algebra.TensorProduct.includeRight

theorem diagonalIdeal_map : (diagonalIdeal F K).map (algebraMap (K ⊗[F] K) B) =
    Ideal.span (Set.range fun x => diagonalRight F K B x - algebraMap K B x) := by
  rw [diagonalIdeal_span, Ideal.map_span, ← Set.range_comp]
  apply congrArg Ideal.span
  apply congrArg Set.range
  funext x
  rw [Function.comp_apply,map_sub,IsScalarTower.algebraMap_apply K (K ⊗[F] K) B]
  rfl

variable [IsLocalization.AtPrime B (diagonalIdeal F K)] [IsLocalRing B]

theorem diagonalIdeal_jacobson :
    (diagonalIdeal F K).map (algebraMap (K ⊗[F] K) B) ≤ Ring.jacobson B := by
  rw [IsLocalization.AtPrime.map_eq_maximalIdeal (diagonalIdeal F K) B]
  rw [← Ideal.jacobson_bot, IsLocalRing.jacobson_eq_maximalIdeal]
  exact bot_ne_top

theorem diagonal_local_generator [IsAlgClosed F] [CharZero K] [IsNoetherianRing B]
    (hk : Algebra.trdeg F K ≤ 1) (D : Derivation F K K) (t : K) (ht : D t = 1) :
    (diagonalIdeal F K).map (algebraMap (K ⊗[F] K) B) ≤
      Ideal.span {diagonalRight F K B t - algebraMap K B t} :=
  diagonal_generator hk D t ht (diagonalRight F K B) _ (IsNoetherian.noetherian _)
    (diagonalIdeal_jacobson F K B) (diagonalIdeal_map F K B)

end
end Q484.Curve




