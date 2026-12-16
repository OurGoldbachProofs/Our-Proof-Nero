import Q473Plus.Volume.ChartAssembly
import Q473Plus.Volume.Matching
import Q473Plus.Volume.Monomial
import Q473Plus.Volume.RegularAux

open scoped Classical

namespace Q473Plus.Volume.Cartier

variable {A M I ι : Type} [AddCommGroup A] [Module ℂ A]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    [∀ i, IsDomain (R i)]

/-- Transition functions on the ambient charts and on the Cartier
boundary. The equations are for local frames and their coefficients. -/
structure BoundaryAtlas (chart : ∀ i, A →ₗ[ℂ] R i) (x : ∀ i, R i) (m : ℕ) where
  O : Type
  left : O → I
  right : O → I
  D : O → Type
  [dRing : ∀ o, CommRing (D o)]
  [dAlg : ∀ o, Algebra ℂ (D o)]
  T : O → Type
  [tRing : ∀ o, CommRing (T o)]
  [tDom : ∀ o, IsDomain (T o)]
  f : ∀ o, Fibre x (left o) →ₐ[ℂ] D o
  g : ∀ o, Fibre x (right o) →ₐ[ℂ] D o
  F : ∀ o, R (left o) →+* T o
  G : ∀ o, R (right o) →+* T o
  π : ∀ o, T o →+* D o
  hf : ∀ o z, f o (Ideal.Quotient.mk (Ideal.span ({x (left o)} : Set _)) z) = π o (F o z)
  hg : ∀ o z, g o (Ideal.Quotient.mk (Ideal.span ({x (right o)} : Set _)) z) = π o (G o z)
  u : ∀ o, T o
  l : ∀ o, T o
  ample : ∀ o, T o
  hne : ∀ o, F o (x (left o)) ≠ 0
  heq : ∀ o, F o (x (left o)) = u o * G o (x (right o))
  hchart : ∀ o s, F o (chart (left o) s) = l o * G o (chart (right o) s)
  twists : ℕ → Type
  [twistAdd : ∀ j, AddCommGroup (twists j)]
  [twistModule : ∀ j, Module ℂ (twists j)]
  localValue : ∀ j i, twists j →ₗ[ℂ] R i
  hb : ∀ j, j < m → ∀ s o, F o (localValue j (left o) s) * l o =
    ample o * G o (localValue j (right o) s) * u o ^ j
  generated : ∀ j, j < m → ∀ i (p : Ideal (Fibre x i)),
    p ∈ associatedPrimes (Fibre x i) (Fibre x i) →
      ∃ s, Ideal.Quotient.mk (Ideal.span ({x i} : Set _)) (localValue j i s) ∉ p

attribute [instance] BoundaryAtlas.dRing BoundaryAtlas.dAlg BoundaryAtlas.tRing BoundaryAtlas.tDom
  BoundaryAtlas.twistAdd BoundaryAtlas.twistModule

theorem BoundaryAtlas.choose_section [Finite I] {chart : ∀ i, A →ₗ[ℂ] R i}
    {x : ∀ i, R i} {m : ℕ} [∀ i, IsNoetherianRing (Fibre x i)]
    (B : BoundaryAtlas chart x m) (j : ℕ) (hj : j < m) :
    ∃ s : B.twists j, ∀ i, Function.Injective (fun z : Fibre x i =>
      Ideal.Quotient.mk (Ideal.span ({x i} : Set _)) (B.localValue j i s) * z) := by
  exact regular_auxiliary_section (R := Fibre x)
    (fun i => (Ideal.Quotient.mkₐ ℂ (Ideal.span ({x i} : Set _))).toLinearMap.comp
      (B.localValue j i)) (B.generated j hj)

def BoundaryAtlas.sections {chart : ∀ i, A →ₗ[ℂ] R i} {x : ∀ i, R i} {m : ℕ}
    (B : BoundaryAtlas chart x m) : Submodule ℂ (∀ i, Fibre x i) :=
  matchingSpace x B.left B.right B.f B.g (fun o => B.π o (B.ample o))

/-- Local monomials in a resolving chart, with all denominators cleared. -/
structure MonomialChart {S : Type} [CommRing S] (ray : Ray)
    (m : ℕ) (ε : ℚ) (t b : S) where
  rank : ℕ
  v : Fin rank → ℕ
  e : ℕ
  n : ℕ
  p : ℕ
  hlen : ray.length = (↑(∑ i, v i) : ℚ)
  he : ray.e = e
  hn : (n : ℚ) = m * ε
  hp : (p : ℚ) = m * (if ε * ray.length < 1 ∧ ray.finiteRay then 1 / ray.order else 0)
  y : S
  coord : Fin rank → S
  unit : Fin rank → S
  hc : ∀ i, coord i = unit i * t ^ (e * v i)
  hy : p ≠ 0 → t ^ e ∣ y
  hb : (∏ i, coord i) ^ n * y ^ p ∣ b

variable [FiniteDimensional ℂ A] [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]

noncomputable def restrictionsFromAtlas [Finite I] {J : Type} {S : J → Type}
    [∀ j, CommRing (S j)] [∀ j, Algebra ℂ (S j)] [∀ j, IsDomain (S j)]
    (m : ℕ) (chart : ∀ i, A →ₗ[ℂ] R i) (logChart : ∀ j, M →ₗ[ℂ] S j)
    (center : J → I) (pullRing : ∀ j, R (center j) →+* S j)
    (x : ι → ∀ i, R i) (hx : ∀ v i, x v i ≠ 0)
    [∀ v i, IsNoetherianRing (Fibre (x v) i)]
    (B : ∀ v, BoundaryAtlas chart (x v) m) [∀ v, FiniteDimensional ℂ (B v).sections]
    (t b : ∀ j, S j) (ray : J → Ray) {ε : ℚ} (hε : 0 ≤ ε)
    (C : ∀ i, MonomialChart (ray i) m ε (t i) (b i))
    (hmark : ∀ j, (ray j).marked ε → ∃ v, t j ∣ pullRing j (x v (center j)))
    (pull : A →ₗ[ℂ] M)
    (faithful : ∃ j, Function.Injective (chart (center j)) ∧
      Function.Injective (pullRing j) ∧ b j ≠ 0)
    (transition : ∀ j s, logChart j (pull s) = b j * pullRing j (chart (center j) s)) :
    Restrictions ι m := by
  have h (i : J) := fixed_part_from_coordinates (ray i) (C i).v (C i).e m
    (C i).n (C i).p ε (C i).hlen (C i).he (C i).hn (C i).hp
    (t i) (C i).y (b i) (C i).coord (C i).unit (C i).hc (C i).hy (C i).hb
  choose k hk using h
  have hinj : Function.Injective pull := by
    obtain ⟨j, hc, hring, hb⟩ := faithful
    intro s t hst
    have he := congrArg (logChart j) hst
    rw [transition, transition] at he
    exact hc (hring (mul_left_cancel₀ hb he))
  choose aux haux using fun v j hj => (B v).choose_section j hj
  refine cartierRestrictions m chart logChart center pullRing x hx (fun v => (B v).sections)
    (fun v j hj i => Ideal.Quotient.mk (Ideal.span ({x v i} : Set _))
      ((B v).localValue j i (aux v j hj))) haux ?_
    t b ray hε k (fun i => (hk i).1) (fun i => (hk i).2) hmark pull hinj transition
  intro v j hj s
  let L := B v
  exact restriction_matches (x v) L.left L.right L.f L.g (fun o => L.π o (L.ample o))
    chart (hx v) L.F L.G L.π L.hf L.hg L.u L.l L.ample (fun _ => rfl)
    L.hne L.heq L.hchart j (fun i => L.localValue j i (aux v j hj))
      (L.hb j hj (aux v j hj)) s

end Q473Plus.Volume.Cartier
