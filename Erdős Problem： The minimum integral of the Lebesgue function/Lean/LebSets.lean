import LebMain
open Real Filter
namespace Leb
noncomputable section

def setIntegral (X : Finset ℝ) :=
  ∫ y in (-1 : ℝ)..1, ∑ z ∈ X, |∏ w ∈ X.erase z, (y-w)/(z-w)|

variable {n : ℕ} {x : Fin n → ℝ}

theorem setIntegral_eq (X : Finset ℝ) (hx : Function.Injective x)
    (range : Set.range x = (X : Set ℝ)) : setIntegral X = integral x := by
  unfold setIntegral integral lebesgue
  congr 1
  funext y
  symm
  refine Finset.sum_bij (fun i _ => x i) ?_ (fun _ _ _ _ e => hx e) ?_ ?_
  · intro i _
    change x i ∈ (X : Set ℝ)
    rw [←range]
    exact ⟨i,rfl⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := (Set.ext_iff.mp range z).mpr hz
    exact ⟨i,Finset.mem_univ i,rfl⟩
  · intro i _
    congr 1
    unfold basis
    refine Finset.prod_bij (fun j _ => x j) ?_ (fun _ _ _ _ e => hx e) ?_ (fun _ _ => rfl)
    · intro j hj
      exact Finset.mem_erase.mpr ⟨hx.ne (Finset.mem_erase.mp hj).1,
        (Set.ext_iff.mp range _).mp ⟨j,rfl⟩⟩
    · intro z hz
      obtain ⟨ne,h⟩ := Finset.mem_erase.mp hz
      obtain ⟨j,rfl⟩ := (Set.ext_iff.mp range z).mpr h
      exact ⟨j,Finset.mem_erase.mpr ⟨fun e => ne (congrArg x e),Finset.mem_univ j⟩,rfl⟩

theorem set_representation {X : Finset ℝ} (hc : X.card = n)
    (hs : ∀ z ∈ X, z ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ x : Fin n → ℝ, Good x ∧ integral x = setIntegral X := by
  let e := (X.equivFinOfCardEq hc).symm
  have inj := Subtype.val_injective.comp e.injective
  refine ⟨fun i => (e i).val,⟨inj,fun i => hs _ (e i).property⟩,(setIntegral_eq X inj ?_).symm⟩
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  intro hz
  exact ⟨e.symm ⟨z,hz⟩,congrArg Subtype.val (e.apply_symm_apply ⟨z,hz⟩)⟩

theorem minimum_set (n : ℕ) : IsLeast
    {v | ∃ X : Finset ℝ, X.card = n ∧ (∀ z ∈ X, z ∈ Set.Icc (-1 : ℝ) 1) ∧ setIntegral X = v}
    (minimum n) := by
  constructor
  · obtain ⟨x,hx,eq⟩ := minimum_attained n
    classical
    refine ⟨Finset.univ.image x, by rw [Finset.card_image_of_injective _ hx.1]; simp, ?_, ?_⟩
    · intro z hz
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      exact hx.2 j
    · exact (setIntegral_eq _ hx.1 (by ext; simp)).trans eq
  · rintro _ ⟨X,hc,hs,rfl⟩
    obtain ⟨x,hx,eq⟩ := set_representation hc hs
    rw [← eq]
    exact minimum_le_integral hx

#print axioms minimum_set
end
end Leb
