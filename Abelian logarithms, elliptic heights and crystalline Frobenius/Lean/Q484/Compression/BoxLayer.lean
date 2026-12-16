import Q484.Compression.BoxCount

namespace Q484.Compression
open Q484.Smooth
noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (full : Finset σ) (m J : ℕ)

theorem retainedBoxEquiv_degree (a : RetainedBox full m J) :
    jetDegree (retainedBoxEquiv full m J a).2.val = blockDegree fullᶜ a.val.val := by
  let e := (Finset.equivFin fullᶜ).symm
  change (∑ j, a.val.val (e j).val) = _
  rw [e.sum_comp (fun i : ↥(fullᶜ : Finset σ) => a.val.val i.val)]
  exact Finset.sum_attach fullᶜ (fun i => a.val.val i)

theorem box_terminal_ratio (hd : 0 < (fullᶜ).card) :
    J * Fintype.card {i : ExponentBox full m (J + full.card * (m-1)) //
      blockDegree fullᶜ i.val < J ∧ J ≤ blockDegree fullᶜ i.val + full.card * (m-1)} ≤
      (fullᶜ).card * (full.card * (m-1)) * Fintype.card (RetainedBox full m J) := by
  let d := (fullᶜ).card
  let T := full.card * (m-1)
  let S := jetIndices d J \ jetIndices d (J-T)
  let A := {i : ExponentBox full m (J + full.card * (m-1)) //
      blockDegree fullᶜ i.val < J ∧ J ≤ blockDegree fullᶜ i.val + full.card * (m-1)}
  let u : A → RetainedBox full m J := fun i => ⟨i.val,i.property.1⟩
  let e := retainedBoxEquiv full m J
  have hs (i : A) : (e (u i)).2.val ∈ S := by
    rw [Finset.mem_sdiff, mem_jetIndices, mem_jetIndices]
    change jetDegree (e (u i)).2.val < J ∧ ¬ jetDegree (e (u i)).2.val < J-T
    rw [show jetDegree (e (u i)).2.val = blockDegree fullᶜ i.val.val from
      retainedBoxEquiv_degree full m J (u i)]
    exact ⟨i.property.1, not_lt.mpr (Nat.sub_le_iff_le_add.mpr i.property.2)⟩
  let f : A → (↥full → Fin m) × ↥S := fun i => ((e (u i)).1, ⟨(e (u i)).2.val,hs i⟩)
  have hf : Function.Injective f := by
    intro i j h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Subtype.val (congrArg Prod.snd h)
    have hij : u i = u j := e.injective (Prod.ext h1 (Subtype.ext h2))
    have h3 := congrArg Subtype.val hij
    exact Subtype.ext h3
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod, Fintype.card_coe] at hc
  refine (Nat.mul_le_mul_left J hc).trans ?_
  rw [Fintype.card_congr e, Fintype.card_prod, ← jetIndices_card_eq]
  calc
    _ = Fintype.card (↥full → Fin m) * (J * S.card) := by ring
    _ ≤ Fintype.card (↥full → Fin m) * (d * T * (jetIndices d J).card) :=
      Nat.mul_le_mul_left _ (jet_terminal_ratio d J T hd)
    _ = _ := by unfold d T; ring

end
end Q484.Compression
