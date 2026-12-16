import Q473Plus.LocalSpectrum
namespace Q473Plus
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {F : ℕ → AddSubgroup X} {G : ℕ → AddSubgroup Y}

def FilteredEquiv.atPrime (e : FilteredEquiv F G) (p : ℕ) :
    FilteredEquiv (primaryLayers id F p) (primaryLayers id G p) where
  equiv := {
    toFun x := ⟨e.equiv x.val,by
      obtain ⟨k,h⟩ := x.property
      exact ⟨k, by rw [← map_nsmul,h,map_zero]⟩⟩
    invFun y := ⟨e.equiv.symm y.val,by
      obtain ⟨k,h⟩ := y.property
      exact ⟨k, by rw [← map_nsmul,h,map_zero]⟩⟩
    left_inv x := Subtype.ext (e.equiv.symm_apply_apply x.val)
    right_inv y := Subtype.ext (e.equiv.apply_symm_apply y.val)
    map_add' x y := Subtype.ext (map_add e.equiv x.val y.val) }
  layer h x := e.layer h x.val

open Q473.Main Q473.Fields Q473.Variety Filter

def SpectrumBound {g d : ℕ} (i : Member g d) (p n : ℕ) : Prop :=
  ∃ (a : ℕ → Fin (2*g) → ℕ) (r : Fin (2*g) → ℚ)
    (b : Fin (2*g) → ℕ → ℚ) (q : ℕ), 0 < q ∧ q ≤ n ∧
    (∀ j, Function.Periodic (b j) q) ∧ (∀ h, Monotone (a h)) ∧
    (∀ j, 0 ≤ r j ∧ (r j).den ≤ n) ∧
    ∀ h ≥ n, Nonempty (PrimaryTower i.variety p h ≃+ (∀ j, ZMod (p ^ a h j))) ∧
      ∀ j, (a h j : ℚ) = r j * 2^h + b j h

theorem SpectrumBound.transfer {g d p n m : ℕ} {i j : Member g d}
    (h : SpectrumBound j p n) (le : n ≤ m)
    (e : FilteredEquiv (layers i.variety) (layers j.variety)) : SpectrumBound i p m := by
  obtain ⟨a,r,b,q,hq,hn,hb,ha,hr,he⟩ := h
  refine ⟨a,r,b,q,hq,hn.trans le,hb,ha,fun t => ⟨(hr t).1,(hr t).2.trans le⟩,?_⟩
  intro k hk
  obtain ⟨⟨f⟩,hf⟩ := he k (le.trans hk)
  exact ⟨⟨((e.atPrime p).restrict k).trans f⟩,hf⟩

end Q473Plus
