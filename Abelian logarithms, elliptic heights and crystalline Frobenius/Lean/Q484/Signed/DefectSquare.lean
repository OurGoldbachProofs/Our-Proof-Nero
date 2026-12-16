import Mathlib

namespace Q484.Signed

variable {A B C D : Type*} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D]
  (f : A →+ B) (g : C →+ D) (a : A →+ C) (b : B →+ D)

theorem defectSquareKer (ha : Function.Injective a) (_hb : Function.Injective b)
    (comm : ∀ x, b (f x) = g (a x)) (hg : Finite g.ker) : Finite f.ker := by
  let i : f.ker → g.ker := fun x => ⟨a x.val, by
    change g (a x.val) = 0
    rw [← comm, show f x.val = 0 from x.property, map_zero]⟩
  exact Finite.of_injective i (fun _ _ h =>
    Subtype.ext (ha (congrArg (fun t : g.ker => t.val) h)))

theorem defectSquareCoker (ha : Function.Surjective a) (hb : Function.Injective b)
    (comm : ∀ x, b (f x) = g (a x)) (hg : Finite (D ⧸ g.range)) :
    Finite (B ⧸ f.range) := by
  let i := QuotientAddGroup.map f.range g.range b (by
    rintro _ ⟨x, rfl⟩
    exact ⟨a x, (comm x).symm⟩)
  apply Finite.of_injective i
  intro x y he
  apply sub_eq_zero.mp
  have hz : i (x - y) = 0 := by rw [map_sub, he, sub_self]
  generalize x - y = z at hz ⊢
  induction z using QuotientAddGroup.induction_on with
  | _ t =>
    have ht : b t ∈ g.range := (QuotientAddGroup.eq_zero_iff _).mp hz
    obtain ⟨c, hc⟩ := ht
    obtain ⟨u, rfl⟩ := ha c
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨u, hb ((comm u).trans hc)⟩

theorem defectSquare (ha : Function.Bijective a) (hb : Function.Bijective b)
    (comm : ∀ x, b (f x) = g (a x)) (hk : Finite g.ker) (hc : Finite (D ⧸ g.range)) :
    Finite f.ker ∧ Finite (B ⧸ f.range) :=
  ⟨defectSquareKer f g a b ha.1 hb.1 comm hk,
   defectSquareCoker f g a b ha.2 hb.1 comm hc⟩

end Q484.Signed
