import EncDanger
import HistoryPadding
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model
open E949.Restriction.Padding E949.Ranked
open scoped FirstOrder
namespace E949.Enc
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {α : Type} [LinearOrder α] [OrderBot α] {ord : α → M} {rat : ℚ → M} {a : M} {X : Frame α}

theorem activeM_iff (r : FrameRep ord rat a X) (A : Iso.Presentation M (X.coord → ℚ))
    (rep : ∀ x, members (A.e x) = Graph r.lab rat x)
    {U : M} {D : Set (X.coord → ℚ)} (hu : members U = A.e '' D) (i : M) :
    i ∈ₘ activeM U ↔ ∃ k ∈ active D, r.lab k = i := by
  rw [mem_activeM]
  constructor
  · rintro ⟨v,hv,hi⟩
    obtain ⟨x,hx,rfl⟩ := (Set.ext_iff.mp hu _).mp hv
    obtain ⟨k,hk,eq⟩ := (mem_dom_graph r.inj (rep x) i).mp hi
    exact ⟨k,mem_active.mpr ⟨x,hx,hk⟩,eq⟩
  · rintro ⟨k,hk,rfl⟩
    obtain ⟨x,hx,hk⟩ := mem_active.mp hk
    exact ⟨A.e x,(Set.ext_iff.mp hu _).mpr ⟨x,hx,rfl⟩,
      (mem_dom_graph r.inj (rep x) _).mpr ⟨k,hk,rfl⟩⟩

theorem dangerM_iff (wf : WellFounded (L_ZFC.Mem (M := M)))
    (r : FrameRep ord rat a X) (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j)
    (zero : ord ⊥ = emptyM M) (A : Iso.Presentation M (X.coord → ℚ))
    (rep : ∀ x, members (A.e x) = Graph r.lab rat x) (rinj : Function.Injective rat)
    (p : X.coord → ℚ) (j : X.coord) {U : M} {D : Set (X.coord → ℚ)}
    (hu : members U = A.e '' D) :
    DangerM A.U A.add A.definable a (A.e p) (r.lab j) U ↔ Danger X p j D := by
  have sub : fSpec a ⊆ₘ A.U := by
    intro z hz
    obtain ⟨x,_,h⟩ := (r.spec _).mp hz
    rw [graph_unique r.lab rat h (rep x)]
    exact A.mem x
  have mem : ∀ x, A.e x ∈ₘ fSpec a ↔ x ∈ X.spectrum := by
    intro x
    rw [r.spec]
    constructor
    · rintro ⟨y,hy,e⟩
      exact (graph_injective r.inj rinj ((rep x).symm.trans e)) ▸ hy
    · exact fun h => ⟨x,h,rep x⟩
  have us : U ⊆ₘ A.U := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := (Set.ext_iff.mp hu _).mp hv
    exact A.mem u
  have fin : IsFiniteM U ↔ D.Finite := by
    rw [finite_absolute wf,hu]
    exact ⟨fun h => h.of_finite_image A.inj.injOn,fun h => h.image _⟩
  have dom : r.lab j ∈ₘ domM (A.e p) ↔ p j ≠ 0 := by
    rw [mem_dom_graph r.inj (rep p)]
    constructor
    · rintro ⟨k,h,e⟩
      exact r.inj e ▸ h
    · exact fun h => ⟨j,h,rfl⟩
  have low := lowDom_iff r lo zero (activeM_iff r A rep hu) j
  have on : ∀ v : M, v ∈ₘ U ↔ ∃ u ∈ D, A.e u = v := fun v => Set.ext_iff.mp hu v
  have nonempty : (∃ u : M, u ∈ₘ U) ↔ D.Nonempty := by
    constructor
    · rintro ⟨v,hv⟩
      obtain ⟨u,h,_⟩ := (on _).mp hv
      exact ⟨u,h⟩
    · rintro ⟨u,h⟩
      exact ⟨A.e u,(on _).mpr ⟨u,h,rfl⟩⟩
  have pos : (∀ u : M, u ∈ₘ U → A.add (A.e p) u ∈ₘ fSpec a) ↔
      ∀ u ∈ D, p + u ∈ X.spectrum := by
    constructor
    · intro h u hu'
      have k := h (A.e u) ((on _).mpr ⟨u,hu',rfl⟩)
      rwa [A.law,mem] at k
    · intro h v hv
      obtain ⟨u,h',rfl⟩ := (on _).mp hv
      rw [A.law,mem]
      exact h u h'
  have hp := A.mem p
  have hj := (r.coord _).mpr ⟨j,rfl⟩
  unfold DangerM Danger
  rw [and_iff_right hp,and_iff_right hj,and_iff_right us,fin,dom,low,nonempty,pos,
    A.law,mem,mem,touches_iff A sub (dyHullM_sub _ _ _ _)]
  simp only [mem_dyHullM_iff wf A, insert_presentation A p hu, dyHull_mix, mem]
  constructor
  · rintro ⟨hf,hj,hl,hn,hs,hp,h2,x,y,⟨c,hx⟩,⟨d,hy⟩,hd⟩
    exact ⟨hj,hl,hn,hf,hs,hp,h2,x,y,c,d,hx,hy,hd⟩
  · rintro ⟨hj,hl,hn,hf,hs,hp,h2,x,y,c,d,hx,hy,hd⟩
    exact ⟨hf,hj,hl,hn,hs,hp,h2,x,y,⟨c,hx⟩,⟨d,hy⟩,hd⟩

theorem dangerM_decode (wf : WellFounded (L_ZFC.Mem (M := M)))
    (r : FrameRep ord rat a X) (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j)
    (zero : ord ⊥ = emptyM M) (A : Iso.Presentation M (X.coord → ℚ))
    (rep : ∀ x, members (A.e x) = Graph r.lab rat x) (rinj : Function.Injective rat)
    {p j U : M} (d : DangerM A.U A.add A.definable a p j U) :
    ∃ x i D, p = A.e x ∧ j = r.lab i ∧ members U = A.e '' D ∧ Danger X x i D := by
  obtain ⟨x,rfl⟩ := (A.rep p).mp d.1
  obtain ⟨i,rfl⟩ := (r.coord j).mp d.2.1
  let D := A.e ⁻¹' members U
  have hs : members U = A.e '' D := by
    ext u
    constructor
    · intro hu
      obtain ⟨v,rfl⟩ := (A.rep _).mp (d.2.2.1 u hu)
      exact ⟨v,hu,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact hv
  exact ⟨x,i,D,rfl,rfl,hs,(dangerM_iff wf r lo zero A rep rinj x i hs).mp d⟩

theorem dangerM_encode (wf : WellFounded (L_ZFC.Mem (M := M)))
    (r : FrameRep ord rat a X) (lo : ∀ i j, ord i ∈ₘ ord j ↔ i < j)
    (zero : ord ⊥ = emptyM M) (A : Iso.Presentation M (X.coord → ℚ))
    (rep : ∀ x, members (A.e x) = Graph r.lab rat x) (rinj : Function.Injective rat)
    {x : X.coord → ℚ} {i : X.coord} {D : Set (X.coord → ℚ)} (d : Danger X x i D) :
    ∃ U, members U = A.e '' D ∧ DangerM A.U A.add A.definable a (A.e x) (r.lab i) U := by
  obtain ⟨U,_,h⟩ := finite_realize (d.2.2.2.1.image A.e)
  exact ⟨U,h,(dangerM_iff wf r lo zero A rep rinj x i h).mpr d⟩

#print axioms dangerM_decode
#print axioms dangerM_encode
#print axioms dangerM_iff
end E949.Enc
