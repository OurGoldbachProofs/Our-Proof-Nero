import Q473Plus.Effect.Match
import Q473Plus.Effect.IntersectionBasis

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module

variable {i P : ℕ} {V Y : Type*} [NormedAddCommGroup V] [Module ℚ V]

abbrev FourLattice (i : ℕ) :=
  (Fin (2*i) → ℤ) × (Fin (2*i) → ℤ)

def fourIntegral (L : AddSubgroup V) : AddSubgroup (Fin 4 → V) where
  carrier := {x | ∀ a, x a ∈ L}
  zero_mem' := fun _ => L.zero_mem
  add_mem' := fun hx hy j => L.add_mem (hx j) (hy j)
  neg_mem' := fun hx j => L.neg_mem (hx j)

noncomputable def energy (x : Fin 4 → V) : ℝ := ∑ a, ‖x a‖ ^ 2

noncomputable def polarForm (x y : Fin 4 → V) : ℝ :=
  (energy (x + y) - energy x - energy y) / 2

theorem marked_of_pullback (D : IntersectionCoordinates i)
    (L : AddSubgroup V) (r : ℝ) (point : PolarPrime P → Y)
    (T : PolarPrime P → (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V))
    (den : ∀ s x, x ∈ fourIntegral L →
      s.p • T s x ∈ fourIntegral L ∧ s.p • (T s).symm x ∈ fourIntegral L)
    (frame : ∀ s : PolarPrime P, intersectionLattice s.p D.j D.Z ≃+
      slice (T s) (fourIntegral L) (Submodule.pi Set.univ (fun _ => shortSpan L r)))
    (b : PolarPrime P → Basis (Fin (4*i)) ℤ (FourLattice i))
    (G : Matrix (Fin (4*i)) (Fin (4*i)) ℝ) (hG : G.det ≠ 0)
    (metric : ∀ (s : PolarPrime P) (x y : intersectionLattice s.p D.j D.Z),
      pairing (b s) G x y = (s.p : ℝ)^2 * polarForm (frame s x).val (frame s y).val)
    (polar : ∀ s t, point s = point t →
      ∃ f : (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V),
        (∀ x, f x ∈ fourIntegral L ↔ x ∈ fourIntegral L) ∧
        ∀ x, energy (T t (f x)) = energy (T s x)) :
    Nonempty (MarkedIntersections Y L i P r) := by
  apply marked_of_gram D L r point
  intro s t he
  obtain ⟨f, hf, hist⟩ := polar s t he
  have hF := conjugated_isometry (T s) (T t) f energy hist
  refine ⟨conjugated (T s) (T t) f, hF, ?_, ?_⟩
  · intro x hx
    exact conjugated_integral (T s) (T t) f (fourIntegral L) s.p t.p
      (fun y hy => (den s y hy).2) (fun y hy => (den t y hy).1)
      (fun y hy => (hf y).mpr hy) x hx
  · intro hs
    let e := sliceEquiv (T s) (T t) f (fourIntegral L) _ hf hs
    let a := (frame s).trans (e.trans (frame t).symm)
    have hn : (intersectionLattice s.p D.j D.Z).index ≠ 0 :=
      (lt_of_lt_of_le (pow_pos s.prime.pos _) (D.index_lower s.prime)).ne'
    have preserve (x y : intersectionLattice s.p D.j D.Z) :
        polarForm (frame t (a x)).val (frame t (a y)).val =
          polarForm (frame s x).val (frame s y).val := by
      have ha (z : intersectionLattice s.p D.j D.Z) :
          frame t (a z) = e (frame s z) := (frame t).apply_symm_apply _
      rw [ha, ha]
      change polarForm (conjugated (T s) (T t) f (frame s x))
        (conjugated (T s) (T t) f (frame s y)) = _
      unfold polarForm
      rw [← map_add, hF, hF, hF]
    obtain ⟨X,Y',hx,hy,heq⟩ := gram_of_equiv (b s) (b t) _ _ hn a s.p t.p G
      (by intro x y; rw [metric, metric, preserve]; ring)
    exact ⟨X,Y',G,hG,hx,hy,heq⟩

end Q473Plus.Effect.Coleman

