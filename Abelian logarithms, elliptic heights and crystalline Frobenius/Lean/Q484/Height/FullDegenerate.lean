import Q484.Height.Descent

namespace Q484.Height

variable {ι K L V : Type*} [Field K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module L V] [Fintype ι] [DecidableEq ι]

/-- The full form evaluated on x,y is B x y + d * (f x * f y). -/
theorem full_degenerate_iff (e : Module.Basis ι L V)
    (B : LinearMap.BilinForm L V) (f : V →ₗ[L] L) (d : L) :
    ¬ (B + d • f.smulRight f).Nondegenerate ↔
      (LinearMap.BilinForm.toMatrix e B +
        d • Matrix.vecMulVec (fun i => f (e i)) (fun i => f (e i))).det = 0 := by
  rw [LinearMap.BilinForm.nondegenerate_iff_det_ne_zero e, not_ne_iff]
  have he : LinearMap.BilinForm.toMatrix e (B + d • f.smulRight f) =
      LinearMap.BilinForm.toMatrix e B +
        d • Matrix.vecMulVec (fun i => f (e i)) (fun i => f (e i)) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, Matrix.add_apply,
      LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [he]

/-- Paper §6.5. Work directly over the field of definition F. The base
field K for transcendence only has to act on the ambient field L. -/
theorem full_exception_descent [Nonempty ι] (F : Subfield L)
    {W : Type*} [AddCommGroup W] [Module F W] (e : Module.Basis ι F W)
    (B : LinearMap.BilinForm F W) (f : W →ₗ[F] F) (h : Sym2 ι → F)
    (entries : ∀ i j, B (e i) (e j) = h s(i,j))
    (hi : AlgebraicIndependent K
      (Sum.elim (fun i => (f (e i) : L)) (fun z => (h z : L)))) :
    ∃ c : F, Transcendental K (c : L) ∧ ∀ d : F,
      ¬ (B + d • f.smulRight f).Nondegenerate ↔ d = c := by
  obtain ⟨hc, ht, he⟩ := fine_exception_descent F (fun i => (f (e i) : L))
    (fun z => (h z : L)) (fun i => (f (e i)).property) (fun z => (h z).property) hi
  let c : F := ⟨_, hc⟩
  refine ⟨c, ht, fun d => ?_⟩
  have hd : (d : L) = (c : L) ↔ d = c := Subtype.val_inj
  rw [full_degenerate_iff e, ← hd, ← he (d : L)]
  let A := LinearMap.BilinForm.toMatrix e B +
    d • Matrix.vecMulVec (fun i => f (e i)) (fun i => f (e i))
  have hm : F.subtype.mapMatrix A = (Matrix.of fun i j => (h s(i,j) : L)) +
      (d : L) • Matrix.vecMulVec (fun i => (f (e i) : L)) (fun i => (f (e i) : L)) := by
    ext i j
    change ((A i j : F) : L) = _
    unfold A
    rw [Matrix.add_apply, LinearMap.BilinForm.toMatrix_apply, entries]
    rfl
  rw [← hm, ← RingHom.map_det]
  exact (map_eq_zero_iff F.subtype F.subtype.injective).symm

end Q484.Height


