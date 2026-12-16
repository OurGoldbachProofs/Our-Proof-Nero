import Q473Plus.Surface.BracketIndex
import Q473Plus.Surface.BracketSmall
import Q473Plus.Exact.RealizationPlane

namespace Q473Plus.Surface
open Q473Plus.Exact.Words
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem padic_power_index (n : ℕ) :
    Nat.card (ℤ_[p] ⧸ Ideal.span ({(p : ℤ_[p])^n} : Set ℤ_[p])) = p^n := by
  let f := (PadicInt.toZModPow (p := p) n).toAddMonoidHom
  have sur : Function.Surjective f := fun x => ⟨(x.val : ℤ_[p]),by simp [f]⟩
  rw [← PadicInt.ker_toZModPow]
  exact (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f sur).toEquiv).trans
    (by simp [Nat.card_eq_fintype_card,ZMod.card])

theorem padic_surfaceP_index (D v w : ℤ_[p]) (L : ℕ) (hu : IsUnit (v^2-D*w^2)) :
    (surfaceP D ((p : ℤ_[p])^L) v w).toAddSubgroup.index = p^(8*L) := by
  change Nat.card ((Fin 4 → ℤ_[p]) ⧸ surfaceP D ((p : ℤ_[p])^L) v w) = _
  rw [surfaceP_index D _ v w hu, ← pow_mul, ← pow_mul,
    padic_power_index, padic_power_index, ← pow_add, ← pow_add]
  congr 1
  omega

def fourScale (j : ℕ) : (Fin 4 → ℤ_[p]) →+ (Fin 4 → ℤ_[p]) where
  toFun x := (p : ℤ_[p])^j • x
  map_zero' := smul_zero _
  map_add' := fun _ _ => smul_add _ _ _

theorem fourScale_inj (j : ℕ) : Function.Injective (fourScale p j) := by
  intro x y h
  funext i
  exact mul_left_cancel₀ (pow_ne_zero j (NeZero.ne (p : ℤ_[p]))) (congrFun h i)

theorem fourScale_index (j : ℕ) : (fourScale p j).range.index = p^(4*j) := by
  let f : (Fin 4 → ℤ_[p]) →+ (Fin 4 → ZMod (p^j)) :=
    { toFun := fun X i => PadicInt.toZModPow j (X i)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have sur : Function.Surjective f := by
    intro X
    exact ⟨fun i => ((X i).val : ℤ_[p]),by ext; simp [f]⟩
  have div (x : ℤ_[p]) : PadicInt.toZModPow j x = 0 ↔ (p : ℤ_[p])^j ∣ x := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  have ker : (fourScale p j).range = f.ker := by
    ext X
    constructor
    · rintro ⟨Y,rfl⟩
      change f (fourScale p j Y) = 0
      exact funext fun i => (div _).mpr ⟨Y i,rfl⟩
    · intro h
      change f X = 0 at h
      choose Y hY using fun i : Fin 4 => (div (X i)).mp (congrFun h i)
      exact ⟨Y,funext fun i => (hY i).symm⟩
  rw [ker]
  refine (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f sur).toEquiv).trans ?_
  simp [Nat.card_eq_fintype_card,Fintype.card_fun,ZMod.card,← pow_mul,Nat.mul_comm]

theorem fourScale_relative (j : ℕ) (H : AddSubgroup (Fin 4 → ℤ_[p])) :
    (H.map (fourScale p j)).relIndex (fourScale p j).range = H.index := by
  let f := fourScale p j
  let e : (Fin 4 → ℤ_[p]) ≃+ f.range :=
    { toEquiv := Equiv.ofInjective f (fourScale_inj p j)
      map_add' := fun x y => Subtype.ext (map_add f x y) }
  have eq : (H.map f).addSubgroupOf f.range = H.comap e.symm.toAddMonoidHom := by
    ext x
    change x.val ∈ H.map f ↔ e.symm x ∈ H
    have hx : f (e.symm x) = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    constructor
    · rintro ⟨y,hy,he⟩
      rwa [← fourScale_inj p j (he.trans hx.symm)]
    · exact fun h => ⟨e.symm x,h,hx⟩
  change ((H.map f).addSubgroupOf f.range).index = _
  rw [eq]
  exact pullback_index _ e.symm.surjective H

theorem surface_relative_index (D c a b v w : ℤ_[p]) (L j m : ℕ)
    (hu : IsUnit (v^2-D*w^2)) (hj : 4*L ≤ j)
    (hm : Nat.card ((Fin 4 → ℤ_[p]) ⧸ surfaceProduct D ((p : ℤ_[p])^L) c a b v w) = p^m) :
    ((surfaceProduct D ((p : ℤ_[p])^L) c a b v w).toAddSubgroup.map
      (fourScale p j)).relIndex (surfaceP D ((p : ℤ_[p])^L) v w).toAddSubgroup =
        p^(4*j+m-8*L) := by
  let H := (surfaceProduct D ((p : ℤ_[p])^L) c a b v w).toAddSubgroup
  let P := (surfaceP D ((p : ℤ_[p])^L) v w).toAddSubgroup
  have hr : H.map (fourScale p j) ≤ (fourScale p j).range := by
    rintro _ ⟨X,_,rfl⟩
    exact ⟨X,rfl⟩
  have hs : (fourScale p j).range ≤ P := by
    rintro _ ⟨X,rfl⟩
    change (p : ℤ_[p])^j • X ∈ surfaceP D ((p : ℤ_[p])^L) v w
    have h := surfaceP_floor D ((p : ℤ_[p])^L) v w ((p : ℤ_[p])^(j-4*L) • X)
    rw [smul_smul, ← pow_mul, ← pow_add, show L*4+(j-4*L) = j by omega] at h
    exact h
  have e := (AddSubgroup.relIndex_mul_index (hr.trans hs)).trans
    (AddSubgroup.relIndex_mul_index hr).symm
  have hP : P.index = p^(8*L) := padic_surfaceP_index p D v w L hu
  have hH : H.index = p^m := hm
  rw [hP,fourScale_relative,hH,fourScale_index,← pow_add] at e
  apply mul_right_cancel₀ (pow_ne_zero (8*L) (Fact.out : p.Prime).ne_zero)
  rw [e,← pow_add,show 4*j+m-8*L+8*L = m+4*j by omega]

end
end Q473Plus.Surface
