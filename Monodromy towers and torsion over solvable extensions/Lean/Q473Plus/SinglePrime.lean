import Q473Plus.PrimaryTower
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

theorem only_primary (p : ℕ)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    (x : SolTorsion A) : x ∈ primaryPart (SolTorsion A) p := by
  obtain ⟨n,hn,he⟩ := x.property.2
  have ht : 0 < addOrderOf x :=
    Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero (show n • x = 0 from Subtype.ext he)) hn
  by_cases h : addOrderOf x = 1
  · exact ⟨0,by simpa [h] using addOrderOf_nsmul_eq_zero x⟩
  have prime : p.Prime := by
    let l := (addOrderOf x).minFac
    have hl := Nat.minFac_prime h
    obtain ⟨y,hy,hne⟩ := primeWitness hl (Nat.minFac_dvd _) ht
    have eq : l = p := Classical.byContradiction (fun ne => hne (away l hl ne y hy))
    exact eq ▸ (show l.Prime from hl)
  let m := (addOrderOf x).divMaxPow p
  have hm : m = 1 := by
    by_contra hne
    have hl := Nat.minFac_prime hne
    have hd : m ∣ addOrderOf x := by
      exact ⟨p ^ padicValNat p (addOrderOf x),(Nat.divMaxPow_mul_pow_padicValNat _ _).symm⟩
    obtain ⟨y,hy,hny⟩ := primeWitness hl ((Nat.minFac_dvd m).trans hd) ht
    exact hny (away m.minFac hl (fun eq =>
      Nat.not_dvd_divMaxPow prime.one_lt ht.ne' (show p ∣ m from Eq.mp (congrArg (fun t => t ∣ m) eq) (Nat.minFac_dvd m))) y hy)
  have eq : m * p ^ padicValNat p (addOrderOf x) = addOrderOf x :=
    Nat.divMaxPow_mul_pow_padicValNat _ _
  rw [hm,one_mul] at eq
  exact ⟨padicValNat p (addOrderOf x),by rw [eq,addOrderOf_nsmul_eq_zero]⟩

noncomputable def singlePrimeLayer (p : ℕ)
    (away : ∀ l : ℕ, l.Prime → l ≠ p → ∀ x : SolTorsion A, l • x = 0 → x = 0)
    (h : ℕ) : PrimaryTower A p h ≃+ ↥(torsionOver A (solvableLayer K h)) := by
  refine AddEquiv.trans ?_ (layerEquiv A h)
  exact { toFun := fun x => ⟨x.val.val,x.property⟩
          invFun := fun x => ⟨⟨x.val,only_primary A p away x.val⟩,x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl }

end Q473Plus

