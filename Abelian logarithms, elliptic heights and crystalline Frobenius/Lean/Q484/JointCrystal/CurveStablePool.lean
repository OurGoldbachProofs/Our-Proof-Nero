import Q484.JointCrystal.CurveStable

namespace Q484.JointCrystal
open Q484.Stopping Finset
open scoped Classical

theorem equation_stable_pool {I G : Type} [Fintype I] [DecidableEq I] [Group G] [Fintype G]
    (F : Set (I → ℤ)) (l d : ℕ) (hd : Fintype.card I ≤ 2^d)
    (hf : ∀ f ∈ F, ∀ i, |f i| ≤ (2:ℤ)^l)
    (pool : Finset ℕ) [∀ p : ↥pool, Fact p.val.Prime]
    (B : ∀ p : ↥pool, Submodule (ZMod p.val) (I → ZMod p.val))
    [∀ p : ↥pool, Fintype (B p →ₗ[ZMod p.val] reducedEquationLattice p.val F)]
    (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
    (ρ : ∀ p : ↥pool, G →* ((I → ZMod p.val) ≃ₗ[ZMod p.val] (I → ZMod p.val)))
    (T : ℕ) (many : 2 * ((d+l)*Fintype.card I + T) ≤ pool.card)
    (hne : pool.Nonempty)
    {r k : ℕ} {b x c a D : ℝ} (size : 8 * (r * k) ≤ pool.card)
    (low : ∀ p ∈ pool, b ≤ 1 / (p : ℝ))
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≤ k * b)
    (budget : c * D ^ (-a / 2) ≤ (x / 2) ^ r)
    (upper : let W := fun p : ↥pool => reducedEquationLattice p.val F
             let Z := ∀ p : ↥pool, B p →ₗ[ZMod p.val] W p
             ∀ z : Z, 3 * (Fintype.card Z *
               (univ.filter (fun g => complementEvent W B h ρ r g z)).card) <
               Fintype.card G * successThreshold c a D (Fintype.card Z)) :
    ∃ U ⊆ pool, T < U.card ∧ ∀ p : ↥pool, p.val ∈ U →
      ∀ g : G, ∀ y ∈ equationSpace (ZMod p.val) F,
        ρ p g y ∈ equationSpace (ZMod p.val) F := by
  obtain ⟨S, hs, stable⟩ := stable_majority
    (fun p : ↥pool => reducedEquationLattice p.val F) B h ρ
    (by simpa using card_pos.mpr hne) (by simpa using size)
    (fun p => by rw [ZMod.card]; exact low _ p.property) h0 h1 hx budget upper
  obtain ⟨z,hz,sz,eq⟩ := reduced_equations_outside_minor F l d hd hf
  let A := S.image Subtype.val
  have sub : A ⊆ pool := by
    intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact i.property
  have hp (p : ℕ) (h : p ∈ A) : p.Prime :=
    (inferInstance : Fact (⟨p,sub h⟩ : ↥pool).val.Prime).out
  have ha : A.card = S.card := card_image_of_injective _ Subtype.val_injective
  rw [Fintype.card_coe] at hs
  obtain ⟨U, hu, ht, good⟩ := primes_avoiding_minor A hp z hz _ T sz (by omega)
  refine ⟨U, fun _ h => sub (hu h), ht, ?_⟩
  intro p hpu
  have hps : p ∈ S := by
    obtain ⟨i, hi, he⟩ := mem_image.mp (hu hpu)
    exact (Subtype.ext he : i = p) ▸ hi
  rw [← eq p.val (good _ hpu).2]
  exact stable p hps

end Q484.JointCrystal
