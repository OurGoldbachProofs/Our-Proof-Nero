import Q484.Crystal.TraceTransportBasis

namespace Q484.Crystal
universe u
variable {R B C T : Type u} [CommRing R] [CommRing B] [CommRing C] [CommRing T]
  [Algebra R B] [Algebra R C] [Algebra R T]
  [Algebra B T] [Algebra C T] [IsScalarTower R B T] [IsScalarTower R C T]

namespace TraceCechBasis
variable (P : TraceCechBasis R B C T)

theorem transport_unique (t : T) (s r : R) (v w : B × C)
    (hv : t = s • P.η.val.2 + (kahlerTotalD R B C T v).2)
    (hw : t = r • P.η.val.2 + (kahlerTotalD R B C T w).2) : s = r := by
  apply sub_eq_zero.mp
  apply P.detect (s-r) (w-v)
  rw [sub_smul,map_sub,Prod.snd_sub]
  calc
    _ = (s • P.η.val.2 + (kahlerTotalD R B C T v).2) -
        (r • P.η.val.2 + (kahlerTotalD R B C T w).2) +
        ((kahlerTotalD R B C T w).2 - (kahlerTotalD R B C T v).2) := by abel
    _ = _ := by rw [← hv,← hw,sub_self,zero_add]

noncomputable def transportResidue : T →ₗ[R] R where
  toFun t := Classical.choose (P.decompose t)
  map_add' t u := by
    obtain ⟨v,hv⟩ := Classical.choose_spec (P.decompose t)
    obtain ⟨w,hw⟩ := Classical.choose_spec (P.decompose u)
    obtain ⟨a,ha⟩ := Classical.choose_spec (P.decompose (t+u))
    refine P.transport_unique _ _ _ a (v+w) ha ?_
    rw [add_smul,map_add,Prod.snd_add]
    exact (congrArg₂ (· + ·) hv hw).trans (by abel)
  map_smul' r t := by
    obtain ⟨v,hv⟩ := Classical.choose_spec (P.decompose t)
    obtain ⟨a,ha⟩ := Classical.choose_spec (P.decompose (r • t))
    refine P.transport_unique _ _ _ a (r • v) ha ?_
    rw [RingHom.id_apply,smul_assoc,map_smul,Prod.smul_snd,← smul_add]
    exact congrArg (r • ·) hv

theorem transport_residue_eta : P.transportResidue P.η.val.2 = 1 := by
  obtain ⟨v,hv⟩ := Classical.choose_spec (P.decompose P.η.val.2)
  exact P.transport_unique _ _ 1 v 0 hv (by simp)

theorem transport_residue_boundary (v : B × C) :
    P.transportResidue (algebraMap B T v.1 - algebraMap C T v.2) = 0 := by
  obtain ⟨w,hw⟩ := Classical.choose_spec (P.decompose (kahlerTotalD R B C T v).2)
  exact P.transport_unique _ _ 0 w v hw (by simp)

end TraceCechBasis
end Q484.Crystal


