import Q473Plus.Effect.Overlattices

namespace Q473Plus.Effect.LatticeGlue

open Overlattices

variable {R L V : Type*} [Ring R] [AddCommGroup L] [AddCommGroup V]
  [Module R L] [Module R V]

variable (π : L →ₗ[R] V) (s : V →ₗ[R] L) (Δ : ℕ) (hs : ∀ v, π (s v) = Δ • v)

include hs in
def embed : L →ₗ[R] (LinearMap.ker π × V) where
  toFun x := (⟨Δ • x - s (π x), by
    change π (Δ • x - s (π x)) = 0
    rw [map_sub, map_nsmul, hs, sub_self]⟩, π x)
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change Δ • (x + y) - s (π (x + y)) = (Δ • x - s (π x)) + (Δ • y - s (π y))
      rw [smul_add, map_add, map_add]
      abel
    · exact π.map_add _ _
  map_smul' a x := by
    apply Prod.ext
    · apply Subtype.ext
      change Δ • (a • x) - s (π (a • x)) = a • (Δ • x - s (π x))
      rw [map_smul, map_smul, smul_sub, smul_comm Δ a]
    · exact π.map_smul _ _

theorem scaled (z : LinearMap.ker π × V) :
    embed π s Δ hs (z.1.val + s z.2) = Δ • z := by
  have hz : π z.1.val = 0 := z.1.property
  apply Prod.ext
  · apply Subtype.ext
    change Δ • (z.1.val + s z.2) - s (π (z.1.val + s z.2)) = Δ • z.1.val
    rw [map_add, hz, zero_add, hs, map_nsmul, smul_add, add_sub_cancel_right]
  · change π (z.1.val + s z.2) = Δ • z.2
    rw [map_add, hz, zero_add, hs]

theorem injective (hinj : Function.Injective (fun x : L => Δ • x)) :
    Function.Injective (embed π s Δ hs) := by
  intro x y h
  have hp : π x = π y := congrArg Prod.snd h
  have hu : Δ • x - s (π x) = Δ • y - s (π y) :=
    congrArg (fun z : LinearMap.ker π × V => z.1.val) h
  rw [hp] at hu
  apply hinj
  simpa using hu

theorem recover {Q ι : Type*} [AddCommGroup Q] [Fintype Q] [DecidableEq Q] [Fintype ι]
    (q : (LinearMap.ker π × V) →+ Q)
    (kernel : ∀ z, q z = 0 → ∃ w, Δ • w = z)
    (b : ι → R) (action : ι → Q → Q)
    (compat : ∀ i z, q (b i • z) = action i (q z)) :
    ∃ t, ∃ ht : t ∈ candidates action,
      (subgroup action t ht).comap q = (embed π s Δ hs).toAddMonoidHom.range := by
  apply complete q (fun i z => b i • z) action compat
  · intro z hz
    obtain ⟨w, rfl⟩ := kernel z hz
    exact ⟨_, scaled π s Δ hs w⟩
  · rintro i z ⟨x, rfl⟩
    exact ⟨b i • x, (embed π s Δ hs).map_smul _ _⟩

end Q473Plus.Effect.LatticeGlue
