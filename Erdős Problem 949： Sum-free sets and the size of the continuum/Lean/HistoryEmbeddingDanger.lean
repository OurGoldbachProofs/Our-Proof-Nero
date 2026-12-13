import HistoryEmbedding

namespace E949.History.Embedding
open E949.Ranked E949.Restriction E949.Restriction.Padding
open scoped Classical

variable {α : Type} [LinearOrder α] [OrderBot α] {I X : Frame α} {src : X.coord → I.coord}
  (e : Embedding I X src)

theorem send_mix {p U x a} (h : Mix p U x a) :
    Mix (e.send p) (e.send '' U) (e.send x) a := by
  induction h with
  | point => exact .point
  | offset hu => exact .offset ⟨_,hu,rfl⟩
  | pair _ _ ih ik =>
    rw [e.labels.midpoint]
    exact .pair ih ik

theorem send_sub (x y : I.coord → ℚ) :
    e.send (x-y) = e.send x - e.send y := by
  rw [sub_eq_add_neg,e.labels.add,e.labels.neg,sub_eq_add_neg]

theorem push_danger {p j U} (h : Danger I p j U) :
    Danger X (e.send p) (e.f j) (e.send '' U) := by
  obtain ⟨mark,small,ne,finite,points,neg,dbl,x,y,a,b,hx,hy,hd⟩ := h
  refine ⟨by rwa [e.labels.1],?_,ne.image _,finite.image _,?_,
    fun hp => neg ((e.exactSpec _).mp hp),?_,e.send x,e.send y,a,b,e.send_mix hx,
    e.send_mix hy,?_⟩
  · rw [e.labels.active_image]
    exact (e.branch.comparison _ (Set.mem_univ _) _ (fun _ _ => Set.mem_univ _)).mp small
  · rintro _ ⟨u,hu,rfl⟩
    rw [← e.labels.add]
    exact (e.exactSpec _).mpr (points _ hu)
  · rw [← e.labels.add]
    exact fun hp => dbl ((e.exactSpec _).mp hp)
  · rw [← e.send_sub]
    exact (e.exactSpec _).mpr hd

theorem mix_supported {ι : Type} {p U x a} {E : Set ι} (h : Mix p U x a)
    (hs : Supported E p) (hu : Carried E U) : Supported E x := by
  induction h with
  | point => exact hs
  | offset hv => exact hu _ hv
  | pair _ _ ih ik =>
    intro i hi
    simp only [mid, ih i hi, ik i hi, add_zero, zero_div]

theorem pull_danger {p j U} (h : Danger X p j U)
    (hs : Supported (Set.range e.f) p) (hu : Carried (Set.range e.f) U) :
    LiftedDanger I X e.f e.send p j U := by
  obtain ⟨mark,small,ne,finite,points,neg,dbl,x,y,a,b,hx,hy,hd⟩ := h
  have mem : j ∈ Set.range e.f := by by_contra hn; exact mark (hs j hn)
  obtain ⟨i,rfl⟩ := mem
  have cp := e.labels.restore hs
  have cu : e.send '' (pull e.f '' U) = U := by
    ext u
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      rwa [e.labels.restore (hu _ hv)]
    · intro hv
      exact ⟨_,⟨u,hv,rfl⟩,e.labels.restore (hu _ hv)⟩
  refine ⟨i,rfl,cp,cu,mark,?_,ne.image _,finite.image _,?_,?_,?_,
    pull e.f x,pull e.f y,a,b,pull_mix _ hx,pull_mix _ hy,?_⟩
  · apply (e.branch.comparison _ (Set.mem_univ _) _ (fun _ _ => Set.mem_univ _)).mpr
    rwa [← e.labels.active_image,cu]
  · rintro _ ⟨v,hv,rfl⟩
    apply (e.exactSpec _).mp
    rw [e.labels.add,cp,e.labels.restore (hu _ hv)]
    exact points _ hv
  · intro hp
    exact neg (cp ▸ (e.exactSpec _).mpr hp)
  · intro hp
    have hn := (e.exactSpec _).mpr hp
    rw [e.labels.add,cp] at hn
    exact dbl hn
  · apply (e.exactSpec _).mp
    rwa [e.send_sub,e.labels.restore (mix_supported hx hs hu),e.labels.restore (mix_supported hy hs hu)]

#print axioms push_danger
#print axioms pull_danger
end E949.History.Embedding
