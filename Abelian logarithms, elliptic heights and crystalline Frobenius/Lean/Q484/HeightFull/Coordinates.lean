import Q484.HeightFull.KernelException

namespace Q484.Height

variable {I K L F W : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    [Field K] [Field L] [Field F] [Algebra K L] [Algebra F L]
    [AddCommGroup W] [Module F W]

/-- The scalar identity defining the two de Rham regulator coordinates
fixes both their order and their signs. The exceptional parameter belongs
to the original field F, with F = ℚₚ allowed directly. -/
theorem regulator_coordinates_and_parameter
    (e : Module.Basis I F W) (B : LinearMap.BilinForm F W)
    (f : W →ₗ[F] F) (h : Sym2 I → F)
    (entries : ∀ i j, B (e i) (e j) = h s(i,j))
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap F L (f (e i)))
      (fun z => algebraMap F L (h z))))
    (r : Bool → F)
    (sw : ∀ c : F, r false - c * r true =
      (LinearMap.BilinForm.toMatrix e B +
        c • Matrix.vecMulVec (fun i => f (e i)) (fun i => f (e i))).det) :
    AlgebraicIndependent K (fun i => algebraMap F L (r i)) ∧
    Transcendental K (algebraMap F L (r false / r true)) ∧
    ∀ c : F, ¬ (B + c • f.smulRight f).Nondegenerate ↔ c = r false / r true := by
  let q := fun i => algebraMap F L (f (e i))
  let H := fun z => algebraMap F L (h z)
  let M := Matrix.of fun i j => H s(i,j)
  let a := dotProduct q (M.adjugate.mulVec q)
  have hr (c : F) : algebraMap F L (r false) - algebraMap F L c * algebraMap F L (r true) =
      M.det + algebraMap F L c * a := by
    have hm : (algebraMap F L).mapMatrix (LinearMap.BilinForm.toMatrix e B +
        c • Matrix.vecMulVec (fun i => f (e i)) (fun i => f (e i))) =
        M + algebraMap F L c • Matrix.vecMulVec q q := by
      ext i j
      simp [Matrix.add_apply, LinearMap.BilinForm.toMatrix_apply, entries, M, H, q,
        Matrix.vecMulVec_apply]
      exact (Algebra.smul_def c _).symm
    rw [← map_mul, ← map_sub, sw, RingHom.map_det, hm, pencil_det]
  have h0 : algebraMap F L (r false) = M.det := by simpa using hr 0
  have h1 : algebraMap F L (r true) = -a := by
    have hh := hr 1
    rw [h0, map_one, one_mul, one_mul, sub_eq_add_neg] at hh
    exact neg_eq_iff_eq_neg.mp (add_left_cancel hh)
  have hi' : AlgebraicIndependent K (fun i => algebraMap F L (r i)) := by
    have he : (fun i => algebraMap F L (r i)) = fun i : Bool => if i then -a else M.det := by
      funext i
      cases i
      · exact h0
      · exact h1
    rw [he]
    exact regulator_signed_independent K q H hi
  have hn : r true ≠ 0 := by
    have ht := hi'.transcendental true
    intro hz
    simp only [hz, map_zero] at ht
    exact ht (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic
  refine ⟨hi', ?_, ?_⟩
  · obtain ⟨c,ht,hc⟩ := fine_exception q H hi
    have he : algebraMap F L (r false / r true) = c := by
      apply (hc _).mp
      rw [pencil_det]
      change M.det + algebraMap F L (r false / r true) * a = 0
      rw [← hr, ← map_mul, div_mul_cancel₀ _ hn, sub_self]
    rw [he]
    exact ht
  · intro c
    rw [full_degenerate_iff e, ← sw, sub_eq_zero, eq_div_iff hn, eq_comm]

end Q484.Height
