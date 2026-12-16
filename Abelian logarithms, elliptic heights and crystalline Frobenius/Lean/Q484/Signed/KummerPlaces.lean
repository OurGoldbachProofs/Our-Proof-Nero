import Q484.Signed.KummerDivision
namespace Q484.Signed

variable {G E ι : Type*} [Group G] [AddCommGroup E] [DistribMulAction G E]
    {D : ι → Type*} [∀ v, Group (D v)] {L : ι → Type*} [∀ v, AddCommGroup (L v)]
    [∀ v, DistribMulAction (D v) (L v)]
    (res : ∀ v, D v →* G) (inc : ∀ v, E →+ L v)
    (equiv : ∀ v (g : D v) x, inc v (res v g • x) = g • inc v x)

def kummerLocallyTrivial (c : G → E) : Prop :=
  ∀ v, ∃ y : L v, ∀ g : D v, inc v (c (res v g)) = g • y - y

include equiv in
theorem kummerLocallyTrivial_sub (c : G → E) (y : E)
    (hc : kummerLocallyTrivial res inc c) :
    kummerLocallyTrivial res inc (fun g => c g - (g • y - y)) := by
  intro v
  obtain ⟨z, hz⟩ := hc v
  refine ⟨z - inc v y, fun g => ?_⟩
  rw [map_sub, hz, map_sub, equiv, smul_sub]
  abel

include equiv in
theorem kummerLocallyTrivial_division (c : G → E) (y : E)
    (hc : ∀ g, c g = g • y - y) :
    kummerLocallyTrivial res inc c := by
  intro v
  exact ⟨inc v y, fun g => by rw [hc, map_sub, equiv]⟩

theorem kummerLocallyTrivial_iff_division (c : G → E) (n : ℕ)
    (hc : ∀ g, n • c g = 0) :
    kummerLocallyTrivial res inc c ↔ ∀ v, ∃ x y : L v,
      (∀ g : D v, g • x = x) ∧ n • y = x ∧
      ∀ g : D v, inc v (c (res v g)) = g • y - y := by
  constructor
  · intro h v
    obtain ⟨y, hy⟩ := h v
    refine ⟨n • y, y, fun g => ?_, rfl, hy⟩
    have he := congrArg (inc v) (hc (res v g))
    rw [map_nsmul, hy, smul_sub, smul_comm n g, map_zero] at he
    exact sub_eq_zero.mp he
  · intro h v
    obtain ⟨_, y, _, _, hy⟩ := h v
    exact ⟨y, hy⟩

end Q484.Signed

