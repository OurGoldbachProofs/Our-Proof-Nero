import Q484.Signed.CMVeloDenominator
import Q484.Signed.CMVeloHeight
import Q484.Signed.CMPointFree

namespace Q484.Signed
open Q484.Height Polynomial
open scoped Classical
local instance cmVeloPullPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

variable (W V : WeierstrassCurve.Affine ℤ)
  [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
  [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
  [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
  (origin : ∀ q : Nat.Primes, BernardiOrigin W q.val)

include origin in
set_option maxHeartbeats 1500000 in
theorem cm_velo_pullback {K : Type*} [Field K] [CharZero K] [DecidableEq K]
    {E E' : WeierstrassCurve.Affine K} (h1 : E.a₁ = 0) (h3 : E.a₃ = 0)
    (f₀ : (W.map (Int.castRingHom ℚ)).Point →+ (V.map (Int.castRingHom ℚ)).Point)
    (f : E.Point →+ E'.Point) [Fintype f.ker]
    (i : (W.map (Int.castRingHom ℚ)).Point →+ E.Point)
    (j : (V.map (Int.castRingHom ℚ)).Point →+ E'.Point)
    (hi : Function.Injective i)
    (xi : ∀ A, sigmaPointX (i A) = (bernardiX A : K))
    (xj : ∀ A, sigmaPointX (j A) = (bernardiX A : K))
    (comm : ∀ A, f (i A) = j (f₀ A))
    (c l : K) (hl : l ≠ 0) (ev : ∀ A : E.Point, f A ≠ 0 →
      (veloA f.ker c).eval (sigmaPointX A) / (veloB f.ker l).eval (sigmaPointX A) =
        sigmaPointX (f A))
    (log : K → K) (hm : ∀ a b : K, a ≠ 0 → b ≠ 0 → log (a*b) = log a + log b)
    (μ : K) (S : K → K) (u : (W.map (Int.castRingHom ℚ)).Point →+ K)
    (v : (V.map (Int.castRingHom ℚ)).Point →+ K)
    (h : (W.map (Int.castRingHom ℚ)).Point → K)
    (g : (V.map (Int.castRingHom ℚ)).Point → K)
    (hq : ∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B)
    (hg : BernardiNormalized (bernardiHeight log bernardiX (fun B => S (v B))) g)
    (scale : ∀ P, v (f₀ P) = l * u P)
    (pull : ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ P, m • P ≠ 0 →
      ∃ D : K, D^2 = (l^2 * ∏ T ∈ (Finset.univ : Finset f.ker).erase 0,
        (sigmaPointX (i (m • P))-sigmaPointX (T : E.Point))) *
        (Nat.sqrt (bernardiX (m • P)).den : K)^(2*Fintype.card f.ker) ∧
      2 * log (D / S (l * u (m • P))) =
        (m : K)^2 * ((Fintype.card f.ker : K)*h P + l*μ*(u P)^2)) :
    ∀ P, g (f₀ P) = (Fintype.card f.ker : K)*h P + l*μ*(u P)^2 := by
  have nz (P : (W.map (Int.castRingHom ℚ)).Point)
      (hp : ∀ k : ℕ, 0 < k → k • P ≠ 0) (m : ℕ) (pos : 0 < m) :
      f (i (m • P)) ≠ 0 := by
    rw [map_nsmul]
    apply cm_point_isogeny_ne f _ m pos
    intro k hk e
    apply hp k hk
    apply hi
    rw [map_nsmul,e,map_zero]
  refine cm_velo_height log hm f₀ bernardiX bernardiX u v l μ (Fintype.card f.ker)
    S h g hq hg scale ?_ (fun A => l^2 * ∏ T ∈ (Finset.univ : Finset f.ker).erase 0,
      (sigmaPointX (i A)-sigmaPointX (T : E.Point))) ?_ pull
  · intro P hp e
    apply nz P hp 1 one_pos
    rw [one_smul,comm,e,map_zero]
  · obtain ⟨n,hn,den⟩ := cm_velo_denominator W V origin h1 h3 f₀ f i j hi xi xj comm c l hl ev
    refine ⟨n,hn,?_⟩
    intro m hd P hp pos
    simp only [xi]
    exact den m hd P hp pos (nz P hp m pos)
end Q484.Signed
