import Q473Plus.TateQuotientEquiv

namespace Q473Plus
open Q473.Main Q473.PrimeBridge Q473.DepthBridge Q473.Variety

variable {K : Type} [Field K] [NumberField K] {A B : AbelianVariety K}
    (f : GroundMap A B) (p : ℕ)

theorem projection_transition (a : quotientTate f.pts p) (n : ℕ) :
    p • (tateProjection f p (n+1) a).val = (tateProjection f p n a).val := by
  change p • f.pts (a.val (n+1+1)) = f.pts (a.val (n+1))
  rw [← map_nsmul,a.property.2.1]

theorem projection_inclusion (a : quotientTate f.pts p) (n : ℕ) :
    (tateProjection f p (n+1) (p • a)).val = (tateProjection f p n a).val := by
  rw [map_nsmul]
  exact projection_transition f p a n


noncomputable def conjugateTate (g : Field.absoluteGaloisGroup K)
    (a : quotientTate f.pts p) : quotientTate f.pts p :=
  ⟨fun i => g • a.val i,by
    refine ⟨?_,fun i => ?_,?_⟩
    · simp [a.property.1]
    · change p • (g • a.val (i+1)) = g • a.val i
      rw [smul_comm,a.property.2.1]
    · change f.pts (g • a.val 1) = 0
      rw [f.equivariant,a.property.2.2,smul_zero]⟩

theorem projection_equivariant (g : Field.absoluteGaloisGroup K)
    (a : quotientTate f.pts p) (n : ℕ) :
    (tateProjection f p n (conjugateTate f p g a)).val =
      g • (tateProjection f p n a).val :=
  f.equivariant g (a.val (n+1))

end Q473Plus
