import Q484.Compression.ExponentBox
import Q484.Smooth.JetLayers

namespace Q484.Compression
open Q484.Smooth
noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ] (full : Finset σ) (m J : ℕ)

abbrev RetainedBox :=
  {a : ExponentBox full m (J + full.card * (m-1)) // blockDegree fullᶜ a.val < J}

private theorem enum_sum (s : Finset σ) (e : Fin s.card ≃ ↥s) (a : σ →₀ ℕ) :
    ∑ j, a (e j).val = blockDegree s a := by
  rw [e.sum_comp (fun i : ↥s => a i.val)]
  exact Finset.sum_attach s (fun i => a i)

def boxCoordinates (e : Fin (fullᶜ).card ≃ ↥(fullᶜ : Finset σ)) :
    RetainedBox full m J → (↥full → Fin m) × JetIndex (fullᶜ).card J :=
  fun a => (fun i => ⟨a.val.val i.val, a.val.full_lt i.val i.property⟩,
    ⟨fun j => a.val.val (e j).val, by
      unfold jetDegree
      rw [enum_sum]
      exact a.property⟩)

theorem boxCoordinates_bijective (e : Fin (fullᶜ).card ≃ ↥(fullᶜ : Finset σ)) :
    Function.Bijective (boxCoordinates full m J e) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply ExponentBox.ext
    apply Finsupp.ext
    intro x
    by_cases hx : x ∈ full
    · exact congrArg Fin.val (congrFun (congrArg Prod.fst h) ⟨x,hx⟩)
    · obtain ⟨j, hj⟩ := e.surjective ⟨x,Finset.mem_compl.mpr hx⟩
      have he : a.val.val (e j).val = b.val.val (e j).val :=
        congrFun (congrArg Subtype.val (congrArg Prod.snd h)) j
      rw [hj] at he
      exact he
  · rintro ⟨f,g⟩
    let a : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun x =>
      if hx : x ∈ full then (f ⟨x,hx⟩).val
      else g.val (e.symm ⟨x,Finset.mem_compl.mpr hx⟩)
    have hf (x : σ) (hx : x ∈ full) : a x = (f ⟨x,hx⟩).val := by
      simp [a,hx]
    have hg (j) : a (e j).val = g.val j := by
      have hn := Finset.mem_compl.mp (e j).property
      simp [a,hn]
    have hp : blockDegree fullᶜ a < J := by
      rw [← enum_sum fullᶜ e]
      simp only [hg]
      exact g.property
    have hm (x : σ) (hx : x ∈ full) : a x < m := by
      rw [hf x hx]
      exact (f ⟨x,hx⟩).isLt
    have ht : a.degree < J + full.card * (m-1) := by
      rw [← blockDegree_split full]
      exact Nat.add_lt_add_of_lt_of_le hp
        (ExponentBox.full_bound (⟨a,hm,Nat.lt_succ_self _⟩ : ExponentBox full m (a.degree+1)))
    refine ⟨⟨⟨a,hm,ht⟩,hp⟩,Prod.ext ?_ ?_⟩
    · exact funext fun i => Fin.ext (hf i.val i.property)
    · exact Subtype.ext (funext hg)

def retainedBoxEquiv :
    RetainedBox full m J ≃ (↥full → Fin m) × JetIndex (fullᶜ).card J :=
  Equiv.ofBijective _ (boxCoordinates_bijective full m J (Finset.equivFin fullᶜ).symm)

theorem retainedBox_card (hd : 0 < (fullᶜ).card) :
    Fintype.card (RetainedBox full m J) =
      m ^ full.card * (J + (fullᶜ).card - 1).choose (fullᶜ).card := by
  rw [Fintype.card_congr (retainedBoxEquiv full m J), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    ← jetIndices_card_eq, jetIndices_card _ _ hd]

end
end Q484.Compression
