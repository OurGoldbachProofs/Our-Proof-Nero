import Q484.Crystal.PlaneSpecialize

namespace Q484.Crystal
open MvPolynomial
noncomputable section
variable {R S : Type*} [CommRing R] [CommRing S]

def planePairBase : MvPolynomial Bool R →ₐ[R] MvPolynomial (Bool ⊕ Bool) R :=
  rename (fun j : Bool => if j then Sum.inr false else Sum.inl false)

def planePairEquation (W : WeierstrassCurve R) (i : Bool → Bool ⊕ Bool) :=
  rename i (planeEquation W)

def planePairRem (a b c d : MvPolynomial Bool R) : MvPolynomial (Bool ⊕ Bool) R :=
  planePairBase a + planePairBase b * X (Sum.inl true) +
  planePairBase c * X (Sum.inr true) +
  planePairBase d * X (Sum.inl true) * X (Sum.inr true)

private def pairH (W : WeierstrassCurve R) (j : Bool) : MvPolynomial Bool R :=
  C W.a₁ * X j + C W.a₃

private def pairF (W : WeierstrassCurve R) (j : Bool) : MvPolynomial Bool R :=
  X j ^ 3 + C W.a₂ * X j ^ 2 + C W.a₄ * X j + C W.a₆

private theorem pairLeft (W : WeierstrassCurve R) :
    planePairEquation W Sum.inl = X (Sum.inl true)^2 +
      planePairBase (pairH W false) * X (Sum.inl true) - planePairBase (pairF W false) := by
  simp [planePairEquation, planeEquation, planeCleared, planePairBase, pairH, pairF]
  <;> ring

private theorem pairRight (W : WeierstrassCurve R) :
    planePairEquation W Sum.inr = X (Sum.inr true)^2 +
      planePairBase (pairH W true) * X (Sum.inr true) - planePairBase (pairF W true) := by
  simp [planePairEquation, planeEquation, planeCleared, planePairBase, pairH, pairF]
  <;> ring

theorem planePair_decompose (W T : WeierstrassCurve R)
    (P : MvPolynomial (Bool ⊕ Bool) R) :
    ∃ (a b c d : MvPolynomial Bool R) (s u : MvPolynomial (Bool ⊕ Bool) R),
      P = planePairRem a b c d + planePairEquation W Sum.inl * s +
        planePairEquation T Sum.inr * u := by
  induction P using MvPolynomial.induction_on with
  | C r => exact ⟨C r,0,0,0,0,0,by simp [planePairRem, planePairBase]⟩
  | add P Q hp hq =>
    obtain ⟨a,b,c,d,s,u,rfl⟩ := hp
    obtain ⟨e,f,g,h,v,w,rfl⟩ := hq
    refine ⟨a+e,b+f,c+g,d+h,s+v,u+w,?_⟩
    simp only [planePairRem, map_add]
    ring
  | mul_X P i hp =>
    obtain ⟨a,b,c,d,s,u,rfl⟩ := hp
    rcases i with j | j <;> cases j
    · refine ⟨a*X false,b*X false,c*X false,d*X false,s*X (Sum.inl false),
        u*X (Sum.inl false),?_⟩
      simp [planePairRem, planePairBase]
      <;> ring
    · refine ⟨b*pairF W false,a-b*pairH W false,d*pairF W false,c-d*pairH W false,
        s*X (Sum.inl true) + planePairBase b + planePairBase d * X (Sum.inr true),
        u*X (Sum.inl true),?_⟩
      simp only [planePairRem, pairLeft, map_mul, map_sub]
      ring
    · refine ⟨a*X true,b*X true,c*X true,d*X true,s*X (Sum.inr false),
        u*X (Sum.inr false),?_⟩
      simp [planePairRem, planePairBase]
      <;> ring
    · refine ⟨c*pairF T true,d*pairF T true,a-c*pairH T true,b-d*pairH T true,
        s*X (Sum.inr true),
        u*X (Sum.inr true) + planePairBase c + planePairBase d * X (Sum.inl true),?_⟩
      simp only [planePairRem, pairRight, map_mul, map_sub]
      ring

private theorem pairRename_map (f : R →+* S) (i : Bool → Bool ⊕ Bool)
    (P : MvPolynomial Bool R) :
    map f (rename i P) = rename i (map f P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add P Q hp hq => simp [hp,hq]
  | mul_X P j hp => simp [hp]

theorem planePair_specialize (f : R →+* S) (W T : WeierstrassCurve R)
    (P : MvPolynomial (Bool ⊕ Bool) R) (a b c d : MvPolynomial Bool R)
    (s u : MvPolynomial (Bool ⊕ Bool) R)
    (eq : P = planePairRem a b c d + planePairEquation W Sum.inl * s +
        planePairEquation T Sum.inr * u) :
    map f P = planePairRem (map f a) (map f b) (map f c) (map f d) +
      planePairEquation (W.map f) Sum.inl * map f s +
      planePairEquation (T.map f) Sum.inr * map f u := by
  rw [eq]
  simp only [planePairRem, planePairBase, planePairEquation, map_add, map_mul,
    map_X, pairRename_map, planeEquation_map]

theorem planePairRem_eval (x y : Bool → R) (a b c d : MvPolynomial Bool R) :
    eval (Sum.elim x y) (planePairRem a b c d) =
      let z : Bool → R := fun j => if j then y false else x false
      eval z a + eval z b * x true + eval z c * y true + eval z d * x true * y true := by
  have h (p : MvPolynomial Bool R) :
      eval (Sum.elim x y) (planePairBase p) =
      eval (fun j : Bool => if j then y false else x false) p := by
    induction p using MvPolynomial.induction_on with
    | C r => simp [planePairBase]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp =>
      simp only [map_mul, hp]
      cases j <;> simp [planePairBase]
  simp only [planePairRem, map_add, map_mul, h, eval_X, Sum.elim_inl, Sum.elim_inr]

end
end Q484.Crystal
