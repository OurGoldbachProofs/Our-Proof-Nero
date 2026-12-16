import Mathlib

/-! A normalized lattice is encoded by its joint reduction, retaining
all congruences among the simple projections. -/

namespace Q473Plus.Exact

variable {p : ℕ} [Fact p.Prime] {ι : Type*}

noncomputable def jointReduction (c : ℕ) (x : ι → ℤ_[p]) : ι → ZMod (p ^ c) :=
  fun i => PadicInt.toZModPow c (x i)

theorem mem_of_jointReduction {c : ℕ} (L : Submodule ℤ_[p] (ι → ℤ_[p]))
    (hL : ∀ z : ι → ℤ_[p], (p : ℤ_[p]) ^ c • z ∈ L)
    (x : ι → ℤ_[p]) :
    jointReduction c x ∈ jointReduction c '' (L : Set (ι → ℤ_[p])) ↔ x ∈ L := by
  constructor
  · rintro ⟨y, hy, he⟩
    have hcoord (i : ι) : ∃ t : ℤ_[p], x i - y i = (p : ℤ_[p]) ^ c * t := by
      have hi : PadicInt.toZModPow c (x i) = PadicInt.toZModPow c (y i) :=
        congrFun he.symm i
      rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
        Ideal.mem_span_singleton] at hi
      exact hi
    choose z hz using hcoord
    have hsub : x - y = (p : ℤ_[p]) ^ c • z := funext hz
    have hm : x - y ∈ L := hsub.symm ▸ hL z
    simpa only [sub_add_cancel] using L.add_mem hm hy
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem jointReduction_ext {c : ℕ} {L M : Submodule ℤ_[p] (ι → ℤ_[p])}
    (hL : ∀ z : ι → ℤ_[p], (p : ℤ_[p]) ^ c • z ∈ L)
    (hM : ∀ z : ι → ℤ_[p], (p : ℤ_[p]) ^ c • z ∈ M)
    (he : jointReduction c '' (L : Set (ι → ℤ_[p])) =
      jointReduction c '' (M : Set (ι → ℤ_[p]))) : L = M := by
  ext x
  rw [← mem_of_jointReduction L hL x, ← mem_of_jointReduction M hM x, he]

theorem normalizedLattices_finite (p : ℕ) [Fact p.Prime] (ι : Type*) [Finite ι]
    (c : ℕ) :
    Finite {L : Submodule ℤ_[p] (ι → ℤ_[p]) //
      ∀ z : ι → ℤ_[p], (p : ℤ_[p]) ^ c • z ∈ L} := by
  letI : NeZero (p ^ c) := ⟨pow_ne_zero c (Fact.out : p.Prime).ne_zero⟩
  refine Finite.of_injective
    (fun L => jointReduction c '' (L.val : Set (ι → ℤ_[p]))) ?_
  intro L M he
  exact Subtype.ext (jointReduction_ext L.property M.property he)

end Q473Plus.Exact
