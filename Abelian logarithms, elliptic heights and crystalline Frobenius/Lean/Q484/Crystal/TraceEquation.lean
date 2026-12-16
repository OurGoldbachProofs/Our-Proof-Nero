import Q484.Crystal.TraceRelation

namespace Q484.Crystal

theorem trace_equation {K L V U : Type*} [Field K] [Field L] [Algebra K L]
    [CommRing V] [CommRing U] [Algebra K V] [Algebra K U] [Algebra L U]
    [IsScalarTower K L U] (g : V →ₐ[K] U)
    (pres : ∀ {J : Type} [Fintype J] (v : J → V),
      LinearIndependent K v → LinearIndependent L (g ∘ v))
    (X Y : V) (hv : LinearIndependent K ![X * Y, -X ^ 2, Y, -X, -1])
    (W : WeierstrassCurve L) [W.IsElliptic]
    (h : g Y ^ 2 + algebraMap L U W.a₁ * g X * g Y + algebraMap L U W.a₃ * g Y =
      g X ^ 3 + algebraMap L U W.a₂ * g X ^ 2 + algebraMap L U W.a₄ * g X +
        algebraMap L U W.a₆) :
    ∃ T : WeierstrassCurve K, T.map (algebraMap K L) = W ∧ T.IsElliptic := by
  let v : Fin 5 → V := ![X * Y, -X ^ 2, Y, -X, -1]
  let c : Fin 5 → L := ![W.a₁, W.a₂, W.a₃, W.a₄, W.a₆]
  have hc : ∑ i, c i • g (v i) = g (X ^ 3 - Y ^ 2) := by
    simp [Fin.sum_univ_succ, c, v, Algebra.smul_def]
    linear_combination h
  obtain ⟨d, _, hd⟩ := trace_relation_of_preserves g.toLinearMap
    (L := L) (fun t => pres t) v hv (X ^ 3 - Y ^ 2) c hc
  let T : WeierstrassCurve K := ⟨d 0, d 1, d 2, d 3, d 4⟩
  have he : T.map (algebraMap K L) = W := by
    rw [WeierstrassCurve.ext_iff]
    exact ⟨hd 0, hd 1, hd 2, hd 3, hd 4⟩
  refine ⟨T, he, ⟨isUnit_iff_ne_zero.mpr ?_⟩⟩
  intro hz
  apply W.isUnit_Δ.ne_zero
  rw [← he, WeierstrassCurve.map_Δ, hz, map_zero]

end Q484.Crystal
