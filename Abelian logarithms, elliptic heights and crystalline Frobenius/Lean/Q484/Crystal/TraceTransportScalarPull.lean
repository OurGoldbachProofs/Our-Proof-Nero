import Q484.Crystal.KahlerPrimitive

namespace Q484.Crystal
open KaehlerDifferential
universe u v
variable {R R' : Type*} {A B : Type u} {A' B' : Type v}
    [CommRing R] [CommRing R'] [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra R R'] [Algebra R A] [Algebra R B] [Algebra R A'] [Algebra R B']
    [Algebra R' A'] [Algebra R' B'] [Algebra A A'] [Algebra B B']
    [IsScalarTower R R' A'] [IsScalarTower R R' B'] [IsScalarTower R A A'] [IsScalarTower R B B']
    {L J : Type*} (P : PrimitiveSystem R B A L) (Q : PrimitiveSystem R' B' A' J) (l : L → J)

theorem trace_transport_scalar_pull
    (pp : ∀ i x y, P.pull i (x • D R B y) = P.f i x • D R A (P.f i y))
    (qp : ∀ i x y, Q.pull i (x • D R' B' y) = Q.f i x • D R' A' (Q.f i y))
    (square : ∀ i z, Q.f (l i) (algebraMap B B' z) = algebraMap A A' (P.f i z))
    (i : L) (w : Ω[B⁄R]) :
    Q.pull (l i) (KaehlerDifferential.map R R' B B' w) =
      KaehlerDifferential.map R R' A A' (P.pull i w) := by
  have hw : w ∈ Submodule.span B (Set.range (D R B)) := by
    rw [span_range_derivation]
    trivial
  suffices ∀ c : B, Q.pull (l i) (KaehlerDifferential.map R R' B B' (c • w)) =
      KaehlerDifferential.map R R' A A' (P.pull i (c • w)) by simpa using this 1
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y,rfl⟩ := hz
    intro x
    rw [map_smul,KaehlerDifferential.map_D,← algebraMap_smul B' x,qp,pp,
      map_smul,KaehlerDifferential.map_D,square,square,algebraMap_smul]
  | zero => simp
  | add x y _ _ hx hy => intro c; simp only [smul_add,map_add,hx,hy]
  | smul a x _ hx => intro c; rw [smul_smul,hx]

theorem trace_transport_scalar_integral
    (pair : ∀ i j x y, Q.integral (l i) (l j)
      (algebraMap B B' x • D R' B' (algebraMap B B' y)) =
        algebraMap A A' (P.integral i j (x • D R B y)))
    (i j : L) (w : Ω[B⁄R]) :
    Q.integral (l i) (l j) (KaehlerDifferential.map R R' B B' w) =
      algebraMap A A' (P.integral i j w) := by
  have hw : w ∈ Submodule.span B (Set.range (D R B)) := by
    rw [span_range_derivation]
    trivial
  suffices ∀ c : B, Q.integral (l i) (l j) (KaehlerDifferential.map R R' B B' (c • w)) =
      algebraMap A A' (P.integral i j (c • w)) by simpa using this 1
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y,rfl⟩ := hz
    intro x
    rw [map_smul,KaehlerDifferential.map_D,← algebraMap_smul B' x,pair]
  | zero => simp
  | add x y _ _ hx hy => intro c; simp only [smul_add,map_add,hx,hy]
  | smul a x _ hx => intro c; rw [smul_smul,hx]

end Q484.Crystal
