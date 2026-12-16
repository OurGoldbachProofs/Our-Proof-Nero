import Q473Plus.Compatible

namespace Q473Plus
variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]
variable {F : ℕ → AddSubgroup A} {G : ℕ → AddSubgroup B}

def restrictBelow {n : ℕ} (e : F n ≃+ G n)
    (res : ∀ i ≤ n, ∀ x : F n, (e x).val ∈ G i ↔ x.val ∈ F i)
    (mf : Monotone F) (mg : Monotone G) (i : ℕ) (hi : i ≤ n) :
    F i ≃+ G i where
  toFun x := ⟨(e ⟨x.val,mf hi x.property⟩).val,
    (res i hi _).mpr x.property⟩
  invFun y := ⟨(e.symm ⟨y.val,mg hi y.property⟩).val,
    (res i hi _).mp (by rw [e.apply_symm_apply];exact y.property)⟩
  left_inv x := Subtype.ext (congrArg (fun z : F n => z.val) (e.symm_apply_apply ⟨x.val,mf hi x.property⟩))
  right_inv y := Subtype.ext (congrArg (fun z : G n => z.val) (e.apply_symm_apply ⟨y.val,mg hi y.property⟩))
  map_add' x y := Subtype.ext (congrArg (fun z : G n => z.val)
    (map_add e ⟨x.val,mf hi x.property⟩ ⟨y.val,mf hi y.property⟩))

theorem finiteWindows [∀ i, Finite (F i)] [∀ i, Finite (G i)]
    (mf : Monotone F) (mg : Monotone G)
    (cf : ∀ x, ∃ h, x ∈ F h) (cg : ∀ y, ∃ h, y ∈ G h)
    (windows : ∀ n, ∃ e : F n ≃+ G n,
       ∀ i ≤ n, ∀ x : F n, (e x).val ∈ G i ↔ x.val ∈ F i) :
    Nonempty (FilteredEquiv F G) := by
  classical
  choose e res using windows
  have approx : ∀ n : ℕ, ∃ f : ∀ i, F i ≃+ G i,
      ∀ i j, i ≤ n → j ≤ n → ∀ (x : F i) (y : F j), x.val = y.val →
        (f i x).val = (f j y).val := by
    intro n
    refine ⟨fun i => if hi : i ≤ n then restrictBelow (e n) (res n) mf mg i hi
      else e i, ?_⟩
    intro i j hi hj x y he
    simp only [dite_eq_left hi, dite_eq_left hj]
    exact congrArg (fun z : G n => z.val) (congrArg (e n)
      (show (⟨x.val,mf hi x.property⟩ : F n) = ⟨y.val,mf hj y.property⟩ from Subtype.ext he))
  obtain ⟨f,hf⟩ := compatibleLimits approx
  exact glueFiltered mf cf cg f hf

end Q473Plus

