import Mathlib

namespace Q484.JointCrystal
open Topology Filter

theorem curveBoxVectorDiskMap {K G : Type*} [NormedField K] [IsUltrametricDist K]
    [AddCommGroup G] (U : AddSubgroup K) (hu : (U : Set K) ∈ 𝓝 (0 : K))
    (j : U →+ G) (κ : K →+ G) :
    ∃ L : AddSubgroup (K × K), (L : Set (K × K)) ∈ 𝓝 0 ∧
      ∃ h : ∀ z : L, z.val.1 ∈ U, (∀ z : L, ‖z.val.2‖ ≤ 1) ∧
        ∃ l : L →+ G, ∀ z : L, l z = j ⟨z.val.1,h z⟩ + κ z.val.2 := by
  let L : AddSubgroup (K × K) :=
    { carrier := {z | z.1 ∈ U ∧ ‖z.2‖ ≤ 1}
      zero_mem' := ⟨U.zero_mem,by simp⟩
      add_mem' := fun {x y} hx hy => ⟨U.add_mem hx.1 hy.1,
        (IsUltrametricDist.norm_add_le_max x.2 y.2).trans (max_le hx.2 hy.2)⟩
      neg_mem' := fun {x} hx => ⟨U.neg_mem hx.1,by change ‖-x.2‖ ≤ 1; rw [norm_neg]; exact hx.2⟩ }
  have h (z : L) : z.val.1 ∈ U := z.property.1
  have hs (z : L) : ‖z.val.2‖ ≤ 1 := z.property.2
  refine ⟨L,?_,h,hs,?_⟩
  · have a : ∀ᶠ z : K × K in 𝓝 0, z.1 ∈ U := continuous_fst.continuousAt.eventually hu
    have b : ∀ᶠ z : K × K in 𝓝 0, ‖z.2‖ < 1 :=
      continuous_snd.norm.continuousAt.eventually (gt_mem_nhds (by simp))
    exact (a.and b).mono (fun z hz => ⟨hz.1,hz.2.le⟩)
  · let f : L →+ U :=
      { toFun := fun z => ⟨z.val.1,h z⟩
        map_zero' := rfl
        map_add' _ _ := rfl }
    let g : L →+ K :=
      { toFun := fun z => z.val.2
        map_zero' := rfl
        map_add' _ _ := rfl }
    exact ⟨j.comp f + κ.comp g,fun _ => rfl⟩

end Q484.JointCrystal

