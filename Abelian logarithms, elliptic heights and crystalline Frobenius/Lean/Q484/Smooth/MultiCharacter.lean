import Q484.Smooth.JointSampling

namespace Q484.Smooth

variable {R G F K B : Type*} [Field K] [Group G] [Fintype R]

noncomputable def multiCharacter (χ : R → B → G →* Kˣ) (a : R → B) :
    (R → G) →* Kˣ where
  toFun b := ∏ r, χ r (a r) (b r)
  map_one' := by simp
  map_mul' b c := by simp [Finset.prod_mul_distrib]

theorem multiCharacter_injective (χ : R → B → G →* Kˣ)
    (hχ : ∀ r, Function.Injective (χ r)) : Function.Injective (multiCharacter χ) := by
  classical
  intro a b h
  funext r
  apply hχ r
  ext g : 1
  let y : R → G := fun s => if s = r then g else 1
  have he (c : R → B) : multiCharacter χ c y = χ r (c r) g := by
    change (∏ s, χ s (c s) (y s)) = _
    rw [Finset.prod_eq_single r]
    · simp [y]
    · intro s _ hs
      simp [y, hs]
    · simp
  rw [← he a, ← he b, h]

theorem multiCharacter_eval (τ : K →+* ℂ) (χ : R → B → G →* Kˣ)
    (p : R → F → B) (V : R → Matrix G F ℂ)
    (hV : ∀ r b f, V r b f = τ (χ r (p r f) b : K))
    (b : R → G) (f : R → F) :
    jointMatrix V b f = τ (multiCharacter χ (fun r => p r (f r)) b : K) := by
  change (∏ r, V r (b r) (f r)) = τ ((∏ r, χ r (p r (f r)) (b r) : Kˣ) : K)
  change _ = τ ((Units.coeHom K) (∏ r, χ r (p r (f r)) (b r)))
  rw [map_prod, map_prod]
  exact Finset.prod_congr rfl (fun r _ => hV r (b r) (f r))

end Q484.Smooth

