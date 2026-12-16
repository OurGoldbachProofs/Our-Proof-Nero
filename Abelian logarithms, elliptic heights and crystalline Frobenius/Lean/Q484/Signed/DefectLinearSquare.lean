import Q484.Signed.DefectSquare

namespace Q484.Signed

theorem defectLinearSquare {A B C D R : Type*} [CommRing R]
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module R C] [Module R D]
    (f : A →+ B) (g : C →ₗ[R] D) (a : A → C) (b : B → D)
    (ha : Function.Bijective a) (hb : Function.Bijective b)
    (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (haa : ∀ x y, a (x+y) = a x + a y) (hba : ∀ x y, b (x+y) = b x + b y)
    (comm : ∀ x, b (f x) = g (a x)) (hk : Finite (LinearMap.ker g))
    (hc : Finite (D ⧸ LinearMap.range g)) :
    Finite f.ker ∧ Finite (B ⧸ f.range) := by
  let a' : A →+ C := { toFun := a, map_zero' := ha0, map_add' := haa }
  let b' : B →+ D := { toFun := b, map_zero' := hb0, map_add' := hba }
  exact defectSquare f g.toAddMonoidHom a' b' ha hb comm hk hc

end Q484.Signed
