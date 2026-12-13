import InitialDefs
import PureFree
import SignedFree

namespace E949.Ranked
variable {ι : Type} (side : ι → Option Bool)
    {A B : Set (ι → ℚ)} {x y : ι → ℚ} {ξ η : ι}

/-- The initial mixed spectrum is sum-free. No rank bounds are required
after the root slice has been proved midpoint closed. -/
theorem initial_free
    (la : ∀ a ∈ A, ∀ i, side i = some true → a i = 0)
    (rb : ∀ b ∈ B, ∀ i, side i = some false → b i = 0)
    (agree : ∀ u : ι → ℚ, (∀ i, side i ≠ none → u i = 0) → (u ∈ A ↔ u ∈ B))
    (fa : Free A) (fb : Free B) (sym : ∀ v ∈ A ∪ B, -v ∈ A ∪ B)
    (lx : ∀ i, side i = some true → x i = 0)
    (ry : ∀ i, side i = some false → y i = 0)
    (hξ : side ξ = some false) (hx : x ξ ≠ 0)
    (hη : side η = some true) (hy : y η ≠ 0)
    (closed : ∀ u ∈ offsets side B y, ∀ v ∈ offsets side B y,
      mid u v ∈ offsets side B y)
    (avoid : ∀ u ∈ dyHull (insert x (offsets side B y)),
      ∀ v ∈ dyHull (insert x (offsets side B y)), u-v ∉ A) :
    Free (initialSpectrum A B x y side) := by
  let C := dyHull (insert x (offsets side B y))
  let P : Set (ι → ℚ) := {t | ∃ u ∈ C, t = y+u}
  have vanish : ∀ u ∈ C, ∀ i, side i = some true → u i = 0 := by
    intro u hu i hi
    exact dyHull_vanish (D := offsets side B y) (lx i hi)
      (fun _ hw => hw.1 i (by simp [hi])) hu
  have root : ∀ u ∈ offsets side B y, u ξ = 0 := fun _ hu => hu.1 ξ (by simp [hξ])
  have zero : ∀ u ∈ C, u ξ = 0 → y+u ∈ B :=
    fun _ hu he => (dyHull_zero hx root closed hu he).2
  have level : ∀ t ∈ P, t η = y η := by
    rintro _ ⟨u,hu,rfl⟩
    rw [Pi.add_apply,vanish u hu η hη,add_zero]
  have mix : ∀ a ∈ A, ∀ b ∈ B, a+b ∉ P := by
    rintro a ha b hb ⟨u,hu,eq⟩
    have off : b-y ∈ offsets side B y := by
      constructor
      · intro i hi
        rw [Pi.sub_apply]
        cases e : side i with
        | none => exact (hi e).elim
        | some s =>
          cases s with
          | false => rw [rb b hb i e,ry i e,sub_self]
          | true =>
            have h := congrFun eq i
            rw [Pi.add_apply,Pi.add_apply,la a ha i e,vanish u hu i e,zero_add,add_zero] at h
            exact sub_eq_zero.mpr h
      · rwa [show y+(b-y) = b by abel]
    apply avoid u hu (b-y) (dyHull_mix.mpr ⟨0,Mix.offset off⟩)
    rw [show u-(b-y) = a by
      calc
        _ = (y+u)-b := by abel
        _ = a := by rw [← eq,add_sub_cancel_right]]
    exact ha
  have repr : initialSpectrum A B x y side =
      (A ∪ B) ∪ {z | ∃ w ∈ P, z = w ∨ z = -w} := by
    ext z
    constructor
    · rintro (h|⟨u,hu,e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨y+u,⟨u,hu,rfl⟩,e⟩
    · rintro (h|⟨_,⟨u,hu,rfl⟩,e⟩)
      · exact Or.inl h
      · exact Or.inr ⟨u,hu,e⟩
  rw [repr]
  apply signed_free _ _ (pure_free side la rb agree fa fb) sym
  · rintro a (ha|ha) b (hb|hb) h
    · have eq := level _ h
      rw [Pi.add_apply,la a ha η hη,la b hb η hη,zero_add] at eq
      exact hy eq.symm
    · exact mix a ha b hb h
    · exact mix b hb a ha (by rwa [add_comm])
    · obtain ⟨u,hu,eq⟩ := h
      have he := congrFun eq ξ
      simp only [Pi.add_apply,rb a ha ξ hξ,rb b hb ξ hξ,ry ξ hξ,zero_add] at he
      exact fb a ha b hb (eq.symm ▸ zero u hu he.symm)
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ (ha|hb)
    · have eq := la _ ha η hη
      simp only [Pi.add_apply,vanish u hu η hη,vanish v hv η hη,add_zero] at eq
      exact hy (by linarith)
    · have eq := rb _ hb ξ hξ
      simp only [Pi.add_apply,ry ξ hξ,zero_add] at eq
      obtain ⟨a,ha⟩ := dyHull_mix.mp hu
      obtain ⟨b,hb'⟩ := dyHull_mix.mp hv
      rw [ha.outside ξ root,hb'.outside ξ root,← add_mul] at eq
      have total := (mul_eq_zero.mp eq).resolve_right hx
      have uz : u ξ = 0 := by rw [ha.outside ξ root,show a = 0 by linarith [ha.bounds.1,hb'.bounds.1],zero_mul]
      have vz : v ξ = 0 := by rw [hb'.outside ξ root,show b = 0 by linarith [ha.bounds.1,hb'.bounds.1],zero_mul]
      exact fb _ (zero u hu uz) _ (zero v hv vz) hb
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ h
    rw [show y+u-(y+v) = u-v by abel] at h
    apply avoid u hu v hv
    apply transfer_left side rb agree h
    intro i hi
    rw [Pi.sub_apply,vanish u hu i hi,vanish v hv i hi,sub_self]
  · intro a ha b hb c hc
    constructor <;> intro eq <;> have e := congrFun eq η <;>
      simp only [Pi.add_apply,Pi.neg_apply,level a ha,level b hb,level c hc] at e <;>
      exact hy (by linarith)

#print axioms initial_free
end E949.Ranked

