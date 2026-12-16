import Q473.Polar.Inverse
import Q473.Polar.Bridge
import Q473Plus.Effect.Match

namespace Q473Plus.Effect.Coleman
open Q473.Polar

variable {X : Type*} [AddCommGroup X] [Module ℚ X] {i P : ℕ}

def unmixed (s : PolarPrime P) : X × X →+ X × X :=
  s.p • polarUnmix s.a s.c

theorem unmixed_apply (s : PolarPrime P) (x : X × X) :
    unmixed s x = polarUnmix s.a s.c (s.p • x) := by
  rw [map_nsmul]
  rfl

theorem unmixed_injective (s : PolarPrime P) :
    Function.Injective (unmixed (X := X) s) := by
  intro x y h
  rw [unmixed_apply, unmixed_apply] at h
  have hm := congrArg (polarMix s.a s.c) h
  rw [polarMix_unmix, polarMix_unmix] at hm
  have hp : (s.p : ℚ) ≠ 0 := by exact_mod_cast s.prime.ne_zero
  rw [← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at hm
  exact smul_right_injective _ hp hm

theorem slice_image (s : PolarPrime P) (Z : X →+ X) (E : AddSubgroup X)
    (S : Submodule ℚ X) (hZ : ∀ x ∈ E, Z x ∈ E) (u : X × X) :
    (∃ x ∈ slice (polarT s.prime.ne_zero s.a s.c Z) (E.prod E) (S.prod S),
      unmixed s x = u) ↔
    u ∈ (E ⊓ S.toAddSubgroup).prod (E ⊓ S.toAddSubgroup) ∧
      ∃ w ∈ E, u.2 - Z u.1 = (s.p ^ 2) • w := by
  rw [← polarT_intersection s.prime.ne_zero s.a s.c Z E S hZ]
  constructor
  · rintro ⟨x,⟨⟨v,hv,rfl⟩,hs⟩,hx⟩
    exact ⟨v,hv,hs,(unmixed_apply s _).symm.trans hx⟩
  · rintro ⟨v,hv,hs,hx⟩
    exact ⟨_,⟨⟨v,hv,rfl⟩,hs⟩,(unmixed_apply s _).trans hx⟩

theorem equiv_common_image {A B C : Type*} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] (f : A →+ C) (g : B →+ C) (hf : Function.Injective f)
    (hg : Function.Injective g) (h : ∀ z, (∃ x, f x = z) ↔ ∃ y, g y = z) :
    ∃ e : A ≃+ B, ∀ x, g (e x) = f x := by
  choose e he using fun x => (h (f x)).mp ⟨x,rfl⟩
  let a : A →+ B :=
    { toFun := e
      map_zero' := hg (by rw [he, map_zero, map_zero])
      map_add' := fun x y => hg (by rw [he, map_add, map_add, he, he]) }
  have ha (x : A) : g (a x) = f x := he x
  have hi : Function.Injective a := by
    intro x y heq
    apply hf
    rw [← ha, ← ha, heq]
  have hs : Function.Surjective a := by
    intro y
    obtain ⟨x,hx⟩ := (h (g y)).mpr ⟨y,rfl⟩
    exact ⟨x,hg ((ha x).trans hx)⟩
  exact ⟨AddEquiv.ofBijective a ⟨hi,hs⟩,ha⟩

end Q473Plus.Effect.Coleman
