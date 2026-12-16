import Q473Plus.Effect.InverseChart

namespace Q473Plus.Effect.Atlas

/-- Coefficients are encoded separately by the chosen number-field model. -/
inductive Formula (R ι : Type) where
  | coeff (a : R)
  | var (i : ι)
  | sub (a b : Formula R ι)
  | add (a b : Formula R ι)
  | mul (a b : Formula R ι)

namespace Formula

variable {R ι : Type}

def lift : Formula R ι → Formula R (Option ι)
  | .coeff a => .coeff a
  | .var i => .var (some i)
  | .sub a b => .sub a.lift b.lift
  | .add a b => .add a.lift b.lift
  | .mul a b => .mul a.lift b.lift

def close (one : R) (eqs : List (Formula R ι)) (f : Formula R ι) :
    List (Formula R (Option ι)) :=
  .sub (.mul f.lift (.var none)) (.coeff one) :: eqs.map lift

open MvPolynomial

variable {F : Type*} [Field F]

noncomputable def poly (c : R → F) : Formula R ι → MvPolynomial ι F
  | .coeff a => C (c a)
  | .var i => X i
  | .sub a b => poly c a - poly c b
  | .add a b => poly c a + poly c b
  | .mul a b => poly c a * poly c b

theorem poly_lift (c : R → F) (a : Formula R ι) :
    poly c a.lift = rename some (poly c a) := by
  induction a <;> simp_all [poly, lift]

theorem poly_close (c : R → F) (one : R) (hone : c one = 1)
    (eqs : List (Formula R ι)) (f : Formula R ι) :
    poly c '' {p | p ∈ close one eqs f} =
      inverseChart (poly c '' {p | p ∈ eqs}) (poly c f) := by
  ext p
  simp only [close, Set.mem_image, Set.mem_ofPred_eq, List.mem_cons, List.mem_map,
    inverseChart, Set.mem_insert_iff]
  constructor
  · rintro ⟨q, rfl | ⟨a,ha,rfl⟩,rfl⟩
    · left
      simp only [poly, poly_lift, hone, map_one]
    · exact Or.inr ⟨_, ⟨a,ha,rfl⟩, (poly_lift c a).symm⟩
  · rintro (rfl | ⟨_,⟨a,ha,rfl⟩,rfl⟩)
    · exact ⟨_, Or.inl rfl, by simp only [poly, poly_lift, hone, map_one]⟩
    · exact ⟨_, Or.inr ⟨a,ha,rfl⟩, poly_lift c a⟩

end Formula
end Q473Plus.Effect.Atlas

