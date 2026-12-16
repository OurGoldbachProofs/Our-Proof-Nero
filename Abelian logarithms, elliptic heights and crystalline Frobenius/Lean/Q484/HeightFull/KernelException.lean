import Q484.Height.PairException

namespace Q484.Height

variable {I K L W : Type} [LinearOrder I] [Fintype I] [Nonempty I]
  [Field K] [Field L] [Algebra K L] [AddCommGroup W]

/-- A single exceptional rank-one perturbation supplies a complement
to the logarithmic kernel over the original coefficient field. -/
theorem kernel_of_exception {F : Type} [Field F] [Module F W]
    (B : LinearMap.BilinForm F W) (f : W →ₗ[F] F)
    (symm : ∀ x y, B x y = B y x) (hB : B.Nondegenerate)
    (c : F) (hc : ¬ (B + c • f.smulRight f).Nondegenerate) :
    (B.restrict (LinearMap.ker f)).Nondegenerate := by
  have existsRad : ∃ y : W, y ≠ 0 ∧ ∀ z, B y z + c * (f y * f z) = 0 := by
    by_contra! h
    apply hc
    constructor
    · intro y hy
      by_contra hn
      obtain ⟨z,hz⟩ := h y hn
      exact hz (hy z)
    · intro y hy
      by_contra hn
      obtain ⟨z,hz⟩ := h y hn
      apply hz
      rw [symm y z, mul_comm (f y)]
      exact hy z
  obtain ⟨y,hy,rad⟩ := existsRad
  have fy : f y ≠ 0 := by
    intro hz
    apply hy
    apply hB.1
    intro z
    simpa [hz] using rad z
  have left : ∀ x : LinearMap.ker f, (∀ z : LinearMap.ker f, B x.val z.val = 0) → x = 0 := by
    intro x hx
    apply Subtype.ext
    change x.val = 0
    apply hB.1
    intro z
    have fx : f x.val = 0 := x.property
    have xy : B x.val y = 0 := by
      rw [symm]
      simpa [fx] using rad x.val
    have hz : z - (f z / f y) • y ∈ LinearMap.ker f := by
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ fy, sub_self]
    have h := hx ⟨_, hz⟩
    change B x.val (z - (f z / f y) • y) = 0 at h
    simpa [map_sub, map_smul, xy] using h
  constructor
  · exact left
  · intro x hx
    apply left
    intro z
    rw [symm]
    exact hx z

theorem kernel_signed_and_exception (F : Subfield L) [Module F W]
    (e : Module.Basis I F W) (B : LinearMap.BilinForm F W)
    (f : W →ₗ[F] F) (h : Sym2 I → F)
    (entries : ∀ i j, B (e i) (e j) = h s(i,j))
    (hi : AlgebraicIndependent K
      (Sum.elim (fun i => (f (e i) : L)) (fun z => (h z : L)))) :
    let M := F.subtype.mapMatrix (LinearMap.BilinForm.toMatrix e B)
    let q := fun i => (f (e i) : L)
    (B.restrict (LinearMap.ker f)).Nondegenerate ∧
    AlgebraicIndependent K (fun u : Bool =>
      if u then -dotProduct q (M.adjugate.mulVec q) else M.det) ∧
    ∃ c : F, Transcendental K (c : L) ∧ ∀ d : F,
      ¬ (B + d • f.smulRight f).Nondegenerate ↔ d = c := by
  have both := signed_and_exception F e B f h entries hi
  refine ⟨?_, both⟩
  obtain ⟨c,ht,hc⟩ := both.2
  have hB : B.Nondegenerate := by
    by_contra hb
    have hz := (hc 0).mp (by simpa using hb)
    subst c
    exact ht (by simpa using (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic)
  refine kernel_of_exception B f ?_ hB c ((hc c).mpr rfl)
  have eq : B = B.flip := by
    apply e.ext
    intro i
    apply e.ext
    intro j
    change B (e i) (e j) = B (e j) (e i)
    rw [entries, entries]
    exact congrArg h Sym2.eq_swap
  exact fun x y => DFunLike.congr_fun (DFunLike.congr_fun eq x) y

end Q484.Height
