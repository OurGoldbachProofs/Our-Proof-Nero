import Q484.Curve.TangentForms

namespace Q484.Curve
open Module
variable {F K B : Type} [Field F] [Field K] [CommRing B] [Algebra F K]
    [Algebra F B] [Algebra K B] [IsScalarTower F K B] [IsAlgClosed F] [CharZero K]

theorem diagonal_first_order (hk : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (q : K →ₐ[F] B) (I : Ideal B)
    (hI : ∀ x, q x - algebraMap K B x ∈ I) (x : K) :
    q x - algebraMap K B x ∈ Ideal.span {q t - algebraMap K B t} ⊔ I ^ 2 := by
  let J := Ideal.span {q t - algebraMap K B t} ⊔ I ^ 2
  let π := Ideal.Quotient.mk J
  let u : K →ₗ[F] B ⧸ J := (Ideal.Quotient.mkₐ F J).toLinearMap.comp
    (q.toLinearMap - (IsScalarTower.toAlgHom F K B).toLinearMap)
  have hu (a) : u a = π (q a - algebraMap K B a) := rfl
  have hm (a b) : u (a*b) = a • u b + b • u a := by
    rw [hu,hu,hu,Algebra.smul_def,Algebra.smul_def]
    change π _ = π (algebraMap K B a) * π _ + π (algebraMap K B b) * π _
    rw [← map_mul,← map_mul,← map_add,← sub_eq_zero,← map_sub,Ideal.Quotient.eq_zero_iff_mem]
    rw [map_mul,map_mul]
    convert (show (q a - algebraMap K B a) * (q b - algebraMap K B b) ∈ J from
      (show I ^ 2 ≤ J from le_sup_right) (show (q a - algebraMap K B a) * (q b - algebraMap K B b) ∈ I ^ 2 by rw [sq]; exact Ideal.mul_mem_mul (hI a) (hI b))) using 1
    ring

  have ht' : u t = 0 := by
    rw [hu,Ideal.Quotient.eq_zero_iff_mem]
    exact (show Ideal.span {q t - algebraMap K B t} ≤ J from le_sup_left) (Ideal.subset_span (Set.mem_singleton _))
  change _ ∈ J
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  change u x = 0
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro φ
  let d : Derivation F K K := Derivation.mk' ((φ.restrictScalars F).comp u) (by
    intro a b
    change φ (u (a*b)) = a • φ (u b) + b • φ (u a)
    rw [hm,map_add,map_smul,map_smul])
  have hd : d t = 0 := by change φ (u t) = 0; rw [ht',map_zero]
  change d x = 0
  rw [curve_tangent_line hk D t ht d,hd,zero_smul]
  rfl


theorem diagonal_generator (hk : Algebra.trdeg F K ≤ 1)
    (D : Derivation F K K) (t : K) (ht : D t = 1)
    (q : K →ₐ[F] B) (I : Ideal B) (hfg : I.FG)
    (hproper : I ≤ Ring.jacobson B)
    (hgen : I = Ideal.span (Set.range fun x => q x - algebraMap K B x)) :
    I ≤ Ideal.span {q t - algebraMap K B t} := by
  have hI (x) : q x - algebraMap K B x ∈ I := by
    rw [hgen]
    exact Ideal.subset_span (Set.mem_range_self x)
  have hle : I ≤ Ideal.span {q t - algebraMap K B t} ⊔ I ^ 2 := by
    apply le_trans (le_of_eq hgen)
    apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact diagonal_first_order hk D t ht q I hI x
  rw [sq] at hle
  exact Submodule.le_of_le_smul_of_le_jacobson hfg hproper hle

end Q484.Curve


