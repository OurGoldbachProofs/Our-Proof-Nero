import Q484.Height.FibreCharacter

namespace Q484.Height
variable {I A L : Type} [LinearOrder I] [AddCommGroup A] [Field L]
  {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
  (π : ∀ j, H j →+ A) (j : PairIndex I)

def characterFibre : AddSubgroup ((I → A) × H j) where
  carrier := {x | π j x.2 = x.1 j.val.1}
  zero_mem' := map_zero (π j)
  add_mem' := by
    intro x y hx hy
    change π j (x.2 + y.2) = x.1 j.val.1 + y.1 j.val.1
    exact (map_add (π j) x.2 y.2).trans (congrArg₂ (· + ·) hx hy)
  neg_mem' := by
    intro x hx
    change π j (-x.2) = -x.1 j.val.1
    exact (map_neg (π j) x.2).trans (congrArg Neg.neg hx)

def characterProjection : fibreGroup π →+ characterFibre π j where
  toFun x := ⟨(fibreProjection π x, fibreComponent π j x), x.property j⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem characterProjection_surjective (hp : ∀ k, Function.Surjective (π k)) :
    Function.Surjective (characterProjection π j) := by
  classical
  intro x
  choose y hy using fun k : PairIndex I => hp k (x.val.1 k.val.1)
  have h : ∀ k, π k (Function.update y j x.val.2 k) = x.val.1 k.val.1 := by
    intro k
    by_cases hk : k = j
    · subst k
      rw [Function.update_self]
      exact x.property
    · rw [Function.update_of_ne hk, hy]
  exact ⟨⟨(x.val.1, Function.update y j x.val.2), h⟩,
    Subtype.ext (Prod.ext rfl (Function.update_self _ _ _))⟩

def torusCoordinate : (PairIndex I → Additive Lˣ) →+ Additive Lˣ where
  toFun z := z j
  map_zero' := rfl
  map_add' _ _ := rfl

variable (i : ∀ k, Additive Lˣ →+ H k)
  (hex : ∀ k y, π k y = 0 ↔ ∃ z, i k z = y)

def characterInjection : Additive Lˣ →+ characterFibre π j where
  toFun z := ⟨(0, i j z), (hex j _).mpr ⟨z,rfl⟩⟩
  map_zero' := Subtype.ext (Prod.ext rfl (map_zero _))
  map_add' x y := Subtype.ext (Prod.ext (zero_add (0 : I → A)).symm (map_add _ x y))

theorem character_square (z : PairIndex I → Additive Lˣ) :
    characterProjection π j (fibreInjection π i hex z) =
      characterInjection π j i hex (torusCoordinate j z) := rfl

theorem character_kernel (hi : Function.Injective (i j)) :
    (characterProjection π j).ker =
      (torusCoordinate (L := L) j).ker.map (fibreInjection π i hex) := by
  ext x
  constructor
  · intro hx
    change characterProjection π j x = 0 at hx
    obtain ⟨z,rfl⟩ := (fibre_exact π i hex x).mp
      (congrArg (fun y : characterFibre π j => y.val.1) hx)
    refine ⟨z, ?_, rfl⟩
    change z j = 0
    apply hi
    rw [map_zero]
    exact congrArg (fun y : characterFibre π j => y.val.2) hx
  · rintro ⟨z,hz,rfl⟩
    change characterProjection π j (fibreInjection π i hex z) = 0
    change torusCoordinate j z = 0 at hz
    rw [character_square, hz, map_zero]

noncomputable def characterQuotient (hp : ∀ k, Function.Surjective (π k))
    (hi : Function.Injective (i j)) :
    (fibreGroup π ⧸ (torusCoordinate (L := L) j).ker.map (fibreInjection π i hex)) ≃+
      characterFibre π j :=
  (QuotientAddGroup.quotientAddEquivOfEq (character_kernel π j i hex hi).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (characterProjection_surjective π j hp))

include hex in
theorem character_pushout {B : Type*} [AddCommGroup B]
    (hp : ∀ k, Function.Surjective (π k)) (hi : Function.Injective (i j))
    (f : fibreGroup π →+ B) (g : Additive Lˣ →+ B)
    (comm : ∀ z, f (fibreInjection π i hex z) = g (torusCoordinate j z)) :
    ∃! u : characterFibre π j →+ B,
      (∀ x, u (characterProjection π j x) = f x) ∧
      (∀ z, u (characterInjection π j i hex z) = g z) := by
  have hs := characterProjection_surjective π j hp
  have same : ∀ x y, characterProjection π j x = characterProjection π j y → f x = f y := by
    intro x y he
    have h : x-y ∈ (characterProjection π j).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, he, sub_self]
    rw [character_kernel π j i hex hi] at h
    obtain ⟨z,hz,hxy⟩ := h
    change torusCoordinate j z = 0 at hz
    apply sub_eq_zero.mp
    rw [← map_sub, ← hxy, comm, hz, map_zero]
  choose s h using hs
  have fac (x) : f (s (characterProjection π j x)) = f x := same _ _ (h _)
  let u : characterFibre π j →+ B :=
    { toFun := fun y => f (s y)
      map_zero' := by rw [← map_zero (characterProjection π j), fac, map_zero]
      map_add' := by
        intro x y
        exact (same (s (x+y)) (s x + s y) (by rw [h,map_add,h,h])).trans (map_add _ _ _) }
  refine ⟨u, ⟨fac, ?_⟩, ?_⟩
  · intro z
    exact (fac (fibreInjection π i hex (fun _ => z))).trans (comm (fun _ => z))
  · intro v hv
    ext y
    obtain ⟨x,rfl⟩ := characterProjection_surjective π j hp y
    exact (hv.1 x).trans (fac x).symm

end Q484.Height


