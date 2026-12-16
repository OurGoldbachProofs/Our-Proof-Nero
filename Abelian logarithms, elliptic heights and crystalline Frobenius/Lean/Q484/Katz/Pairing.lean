import Q484.Katz.Frames

namespace Q484.Katz.Frames
open ModelData
variable {F K : Type} [Field F] [NormedField K] [Algebra F K] [CharZero K]
    {V : WeierstrassCurve K → Type} [∀ W, AddCommGroup (V W)] [∀ W, Module K (V W)]
    (D : Frames F K V)

theorem coordinates (v : Fin 2 → K) :
    v = v 0 • ![(1 : K),0] + v 1 • ![(0 : K),1] := by
  funext i
  fin_cases i <;> simp

theorem symplectic_coordinates {W : WeierstrassCurve K}
    (e : (Fin 2 → K) ≃ₗ[K] V W) (alt : ∀ v, D.pairing W v v = 0)
    (normal : D.pairing W (e ![1,0]) (e ![0,1]) = 1)
    (v w : Fin 2 → K) : D.pairing W (e v) (e w) = alternating v w := by
  have swap : D.pairing W (e ![0,1]) (e ![1,0]) = -1 := by
    have h := alt (e ![1,0] + e ![0,1])
    simp only [map_add,LinearMap.add_apply,alt,normal] at h
    linear_combination h
  conv => lhs; rw [coordinates v,coordinates w]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    smul_eq_mul,normal,alt,swap,alternating]
  ring

theorem compatibility_basis {W : WeierstrassCurve K}
    (alt : ∀ v, D.pairing W v v = 0)
    (hs : D.pairing W (D.short W ![1,0]) (D.short W ![0,1]) = 1)
    (hc : D.pairing W (D.center W ![1,0]) (D.center W ![0,1]) = 1)
    (hl : ∀ v, D.phi W (D.center W v) =
      D.center W (((D.lift W).map (algebraMap F K)).mulVec v)) :
    D.data.compatible W :=
  D.compatibility (D.symplectic_coordinates (D.short W) alt hs)
    (D.symplectic_coordinates (D.center W) alt hc) hl

end Q484.Katz.Frames
