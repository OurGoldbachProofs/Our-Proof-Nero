import Q484.Signed.CMCharacter
import Q484.Signed.CMDescent
import Q484.Rank.Tensor

namespace Q484.Signed
open Q484.Rank
open scoped TensorProduct

theorem character_transport_injective {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (i : A →+ B) (hi : Function.Injective i) (f : B →+ C) [Fintype f.ker] :
    Function.Injective ((f.comp i).toIntLinearMap.baseChange ℚ) := by
  let t := (f.comp i).toIntLinearMap.baseChange ℚ
  apply (injective_iff_map_eq_zero t).mpr
  intro x hx
  obtain ⟨a,ha,y,hy⟩ := rationalTensor_denominator x
  have hz : rationalTensor C (f (i y)) = 0 := by
    change t (rationalTensor A y) = 0
    rw [← hy,map_zsmul,hx,smul_zero]
  obtain ⟨b,hb,hby⟩ := (rationalTensor_eq_zero_iff _).mp hz
  have hm : i (b • y) ∈ f.ker := by
    change f (i (b • y)) = 0
    rw [map_zsmul,map_zsmul,hby]
  have hk : Nat.card f.ker • i (b • y) = 0 := by
    exact congrArg Subtype.val (show Nat.card f.ker • (⟨_,hm⟩ : f.ker) = 0 from
      card_nsmul_eq_zero')
  have hzero : rationalTensor A y = 0 := by
    apply (rationalTensor_eq_zero_iff _).mpr
    refine ⟨(Nat.card f.ker : ℤ) * b, mul_ne_zero (Int.ofNat_ne_zero.mpr Nat.card_pos.ne') hb, ?_⟩
    rw [mul_smul]
    apply hi
    rw [map_zsmul,map_zero]
    simpa using hk
  rw [hzero,← Int.cast_smul_eq_zsmul ℚ] at hy
  exact (smul_eq_zero.mp hy).resolve_left (Int.cast_ne_zero.mpr ha)

theorem character_independent_of_blocks {I L V : Type*} [Field L] [AddCommGroup V]
    [Module L V] {ι : I → Type*} (P : ∀ i, ι i → V)
    (h : ∀ s : Finset I, LinearIndependent L
      (fun a : Σ i : ↥s, ι i.val => P a.1.val a.2)) :
    LinearIndependent L (fun a : Σ i, ι i => P a.1 a.2) := by
  classical
  apply linearIndependent_iff'.mpr
  intro s c hc a ha
  let t := s.image Sigma.fst
  let e : ↥s → Σ i : ↥t, ι i.val := fun x =>
    ⟨⟨x.val.1,Finset.mem_image_of_mem Sigma.fst x.property⟩,x.val.2⟩
  have he : Function.Injective e := by
    intro x y hh
    exact Subtype.ext (congrArg (fun z : Σ i : ↥t, ι i.val =>
      (⟨z.1.val,z.2⟩ : Σ i, ι i)) hh)
  apply Fintype.linearIndependent_iff.mp ((h t).comp e he) (fun x => c x.val) _ ⟨a,ha⟩
  change ∑ x : ↥s, c x.val • P x.val.1 x.val.2 = 0
  exact (Finset.sum_attach s (fun x => c x • P x.1 x.2)).trans hc

theorem character_transport_union {I L V G : Type*} [Field L] [Algebra ℚ L]
    [AddCommGroup V] [Module ℚ V] [Module L V] [IsScalarTower ℚ L V]
    [Group G] {ι : I → Type*} [∀ i, Fintype (ι i)]
    (P : ∀ i, ι i → V) (hp : ∀ i, LinearIndependent ℚ (P i))
    (σ : L ≃ₐ[ℚ] L) (hinv : Function.Involutive σ)
    (hfix : ∀ a : L, σ a = a → ∃ b : ℚ, algebraMap ℚ L b = a)
    (τ : I → V →+ V) (hτ : ∀ i (a : L) (x : V), τ i (a • x) = σ a • τ i x)
    (hP : ∀ i j, τ i (P i j) = P i j)
    (χ : I → G →* L) (hd : Function.Injective χ) (ρ : G → Module.End L V)
    (he : ∀ g i j, ρ g (P i j) = χ i g • P i j) :
    LinearIndependent L (fun a : Σ i, ι i => P a.1 a.2) ∧
    LinearIndependent ℚ (fun a : Σ i, ι i => P a.1 a.2) := by
  have h : LinearIndependent L (fun a : Σ i, ι i => P a.1 a.2) := by
    apply character_independent_of_blocks P
    intro s
    exact character_union_independent (fun i : ↥s => χ i.val) (hd.comp Subtype.val_injective)
      ρ (fun i : ↥s => P i.val) (fun g i => he g i.val)
      (fun i => cm_fixed_independent σ hinv hfix (τ i.val) (hτ i.val)
        (P i.val) (hP i.val) (hp i.val))
  refine ⟨h, linearIndependent_iff'.mpr ?_⟩
  intro s c hc a ha
  apply (algebraMap ℚ L).injective
  rw [map_zero]
  exact linearIndependent_iff'.mp h s (fun j => algebraMap ℚ L (c j))
    (by simpa only [algebraMap_smul] using hc) a ha

end Q484.Signed
