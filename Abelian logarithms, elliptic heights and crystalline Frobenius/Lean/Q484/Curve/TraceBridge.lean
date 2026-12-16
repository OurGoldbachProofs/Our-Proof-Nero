import Q484.Curve.TraceRank
import Q484.Curve.Descent

namespace Q484.Curve

open Module

noncomputable section
variable {G B L C : Type*} [AddCommGroup G] [AddCommGroup B]
  [AddCommGroup L] [AddCommGroup C]

def doubles (G : Type*) [AddCommGroup G] : AddSubgroup G :=
  (AddMonoidHom.id G + AddMonoidHom.id G).range

abbrev ModTwo (G : Type*) [AddCommGroup G] := G ⧸ doubles G

instance modTwoModule : Module (ZMod 2) (ModTwo G) :=
  QuotientAddGroup.zmodModule (fun x => ⟨x, (two_nsmul x).symm⟩)

def onModTwo (f : G →+ B) : ModTwo G →ₗ[ZMod 2] ModTwo B :=
  (QuotientAddGroup.map (doubles G) (doubles B) f (by
    rintro _ ⟨x, rfl⟩
    exact ⟨f x, (map_add f x x).symm⟩)).toZModLinearMap 2

theorem onModTwo_mk (f : G →+ B) (x : G) :
    onModTwo f (QuotientAddGroup.mk x) = QuotientAddGroup.mk (f x) := rfl

theorem onModTwo_square (f : G →+ B) (g : B →+ C)
    (a : G →+ L) (b : L →+ C) (comm : ∀ x, g (f x) = b (a x))
    (x : ModTwo G) : onModTwo g (onModTwo f x) = onModTwo b (onModTwo a x) := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [onModTwo_mk, onModTwo_mk, onModTwo_mk, onModTwo_mk, comm]

theorem splitFive (tr : G →+ B) (incl : B →+ G) (deg : ∀ x, tr (incl x) = 5 • x)
    (x : ModTwo B) : onModTwo tr (onModTwo incl x) = x := by
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [onModTwo_mk, onModTwo_mk, deg]
  apply (QuotientAddGroup.eq).mpr
  refine ⟨-(y+y), ?_⟩
  change -(y+y) + -(y+y) = -(5 • y) + y
  abel

/-- The correction term is the same on both sides for full rational
two-torsion. Use ranks for the global groups and field degrees locally. -/
theorem traceDimension [FiniteDimensional (ZMod 2) (ModTwo G)]
    [FiniteDimensional (ZMod 2) (ModTwo B)]
    (tr : G →+ B) (incl : B →+ G) (deg : ∀ x, tr (incl x) = 5 • x)
    {r s : ℕ} (hg : finrank (ZMod 2) (ModTwo G) = r + 2)
    (hb : finrank (ZMod 2) (ModTwo B) = s + 2) :
    finrank (ZMod 2) (LinearMap.ker (onModTwo tr)) + s = r := by
  have hr : LinearMap.range (onModTwo tr) = ⊤ :=
    LinearMap.range_eq_top.mpr (fun x => ⟨_, splitFive tr incl deg x⟩)
  have h := (onModTwo tr).finrank_range_add_finrank_ker
  rw [hr, finrank_top] at h
  omega

def traceLocalization (tr : G →+ B) (localTr : L →+ C)
    (loc : G →+ L) (base : B →+ C) (comm : ∀ x, localTr (loc x) = base (tr x)) :
    LinearMap.ker (onModTwo tr) →ₗ[ZMod 2] LinearMap.ker (onModTwo localTr) :=
  ((onModTwo loc).comp (LinearMap.ker (onModTwo tr)).subtype).codRestrict _ (by
    intro x
    change onModTwo localTr (onModTwo loc x.val) = 0
    rw [onModTwo_square loc localTr tr base comm, show onModTwo tr x.val = 0 from x.property,
      map_zero])

theorem projectGlobalPoints {D : Type*} [AddCommGroup D] [Module (ZMod 2) D]
    [FiniteDimensional (ZMod 2) D] [FiniteDimensional (ZMod 2) (ModTwo G)]
    [FiniteDimensional (ZMod 2) (ModTwo B)]
    (tr : G →+ B) (incl : B →+ G) (deg : ∀ x, tr (incl x) = 5 • x)
    (localTr : L →+ C) (inclLocal : C →+ L)
    (loc : G →+ L) (base : B →+ C) (comm : ∀ x, localTr (loc x) = base (tr x))
    (res : ∀ x, loc (incl x) = inclLocal (base x))
    (pts : D →ₗ[ZMod 2] ModTwo G)
    (vanish : ∀ x, onModTwo localTr (onModTwo loc (pts x)) = 0) :
    ∃ p : D →ₗ[ZMod 2] LinearMap.ker (onModTwo tr),
      ∀ x, (traceLocalization tr localTr loc base comm (p x)).val = onModTwo loc (pts x) := by
  apply project_trace_points (onModTwo tr) (onModTwo incl) (onModTwo loc)
    (onModTwo base) (onModTwo inclLocal) pts (splitFive tr incl deg)
    (onModTwo_square incl loc base inclLocal res)
  intro x
  rw [← onModTwo_square loc localTr tr base comm, vanish]

/-- The local generator preserves the trace kernel. -/
def traceBridgeAction (tr : G →+ B) (σ : G →+ G) (inv : ∀ x, tr (σ x) = tr x) :
    Module.End (ZMod 2) (LinearMap.ker (onModTwo tr)) :=
  ((onModTwo σ).comp (LinearMap.ker (onModTwo tr)).subtype).codRestrict _ (by
    intro x
    have h : ∀ y, onModTwo tr (onModTwo σ y) = onModTwo tr y := by
      intro y
      obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [onModTwo_mk, onModTwo_mk, onModTwo_mk, inv]
    exact (h x.val).trans x.property)

theorem traceBridgeAction_sum (tr : G →+ B) (incl : B →+ G) (σ : G →+ G)
    (inv : ∀ x, tr (σ x) = tr x)
    (sum : ∀ y, y + σ y + σ (σ y) + σ (σ (σ y)) + σ (σ (σ (σ y))) = incl (tr y))
    (x : LinearMap.ker (onModTwo tr)) :
    let T := traceBridgeAction tr σ inv
    x + T x + T (T x) + T (T (T x)) + T (T (T (T x))) = 0 := by
  let s := onModTwo σ
  have h : ∀ y, y + s y + s (s y) + s (s (s y)) + s (s (s (s y))) =
      onModTwo incl (onModTwo tr y) := by
    intro y
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective y
    exact congrArg (fun w : G => (QuotientAddGroup.mk w : ModTwo G)) (sum z)
  apply Subtype.ext
  exact (h x.val).trans (by
    change onModTwo incl (onModTwo tr x.val) = 0
    rw [show onModTwo tr x.val = 0 from x.property, map_zero])

/-- Assembly of §12 on the actual four quotients. The Kummer coordinates
are supplied on the trace kernels, except for the first local coordinate
which is evaluated on the original points before rational projection. -/
theorem globalRankDifference [FiniteDimensional (ZMod 2) (ModTwo G)]
    [FiniteDimensional (ZMod 2) (ModTwo B)] [FiniteDimensional (ZMod 2) (ModTwo L)]
    [FiniteDimensional (ZMod 2) (ModTwo C)]
    {D S U : Type*} [AddCommGroup D] [Module (ZMod 2) D] [FiniteDimensional (ZMod 2) D]
    [AddCommGroup S] [Module (ZMod 2) S] [FiniteDimensional (ZMod 2) S]
    [AddCommGroup U] [Module (ZMod 2) U]
    (tr : G →+ B) (incl : B →+ G) (deg : ∀ x, tr (incl x) = 5 • x)
    (lt : L →+ C) (li : C →+ L) (ldeg : ∀ x, lt (li x) = 5 • x)
    (loc : G →+ L) (base : B →+ C) (comm : ∀ x, lt (loc x) = base (tr x))
    (res : ∀ x, loc (incl x) = li (base x))
    {r s : ℕ} (hg : finrank (ZMod 2) (ModTwo G) = r + 2)
    (hb : finrank (ZMod 2) (ModTwo B) = s + 2)
    (hl : finrank (ZMod 2) (ModTwo L) = 7) (hc : finrank (ZMod 2) (ModTwo C) = 3)
    (σ : L →+ L) (inv : ∀ x, lt (σ x) = lt x)
    (sum : ∀ y, y + σ y + σ (σ y) + σ (σ (σ y)) + σ (σ (σ (σ y))) = li (lt y))
    (pts : D →ₗ[ZMod 2] ModTwo G) (hd : finrank (ZMod 2) D = 2)
    (vanish : ∀ x, onModTwo lt (onModTwo loc (pts x)) = 0)
    (norm : S →ₗ[ZMod 2] U) (total : finrank (ZMod 2) S ≤ 4)
    (hr : 2 ≤ finrank (ZMod 2) (LinearMap.range norm))
    (a b : LinearMap.ker (onModTwo tr) →ₗ[ZMod 2] LinearMap.ker norm)
    (pair : Function.Injective (a.prod b))
    (j : LinearMap.ker norm →ₗ[ZMod 2] U) (u v : ModTwo L →ₗ[ZMod 2] U)
    (hu : ∀ x : LinearMap.ker (onModTwo tr), u (onModTwo loc x.val) = j (a x))
    (hv : ∀ x : LinearMap.ker (onModTwo tr), v (onModTwo loc x.val) = j (b x))
    (ind : Function.Injective (u.comp ((onModTwo loc).comp pts)))
    (act : U →ₗ[ZMod 2] U) (eqv : ∀ y, u (onModTwo σ y) = act (u y)) :
    r = s + 2 := by
  obtain ⟨p,hp⟩ := projectGlobalPoints tr incl deg lt li loc base comm res pts vanish
  have dim := traceDimension (r := 5) (s := 1) lt li ldeg hl hc
  have hi : Function.Injective (j.comp (a.comp p)) := by
    intro x y h
    apply ind
    change j (a (p x)) = j (a (p y)) at h
    change u (onModTwo loc (pts x)) = u (onModTwo loc (pts y))
    rw [← hp, ← hp]
    exact (hu (p x)).trans (h.trans (hu (p y)).symm)
  have d := traceRankTwo norm total hr p a b (traceLocalization tr lt loc base comm) j
    (u.comp (LinearMap.ker (onModTwo lt)).subtype)
    (v.comp (LinearMap.ker (onModTwo lt)).subtype) hd hi pair hu hv
    (by omega) (traceBridgeAction lt σ inv) (traceBridgeAction_sum lt li σ inv sum) act
    (fun x => eqv x.val)
  have g := traceDimension tr incl deg hg hb
  omega

end
end Q484.Curve


