import Q484.Crystal.PDEnvelopeSwitch

namespace Q484.Crystal
variable (A : Type*) [CommRing A] {S T : Type*} [CommRing S] [CommRing T]
    [Algebra A S] [Algebra A T] {I : Ideal S} {J : Ideal T}

def pdFreeTo (h : DividedPowers I) (x : S) (k : DividedPowers J) : Prop :=
  ∀ t ∈ J, ∃! f : S →ₐ[A] T, h.IsDPMorphism k f.toRingHom ∧ f x = t

variable {A}

private theorem pdFree_inverse (h : DividedPowers I) (k : DividedPowers J)
    {x : S} (mx : x ∈ I) (free : pdFreeTo A h x h)
    (f : S →ₐ[A] T) (g : T →ₐ[A] S) (hf : h.IsDPMorphism k f.toRingHom)
    (hg : k.IsDPMorphism h g.toRingHom) (he : g (f x) = x) :
    Function.LeftInverse g f := by
  have hid : h.IsDPMorphism h (RingHom.id S) :=
    ⟨by simp,fun _ _ => rfl⟩
  have eq : g.comp f = AlgHom.id A S :=
    (free x mx).unique ⟨DividedPowers.IsDPMorphism.comp h hg hf,he⟩ ⟨hid,rfl⟩
  exact fun z => DFunLike.congr_fun eq z

structure PDPair (W : WeierstrassCurve.Affine A) (b c : A)
    (I : Ideal S) (x y : S) : Prop where
  mx : x ∈ I
  my : y ∈ I
  eq : (W.map (algebraMap A S)).Equation (algebraMap A S b + x) (algebraMap A S c + y)
  hx : IsUnit (algebraMap A S W.a₁*(algebraMap A S c + y) -
    (3*(algebraMap A S b + x)^2 + 2*algebraMap A S W.a₂*(algebraMap A S b + x) +
      algebraMap A S W.a₄))
  hy : IsUnit (2*(algebraMap A S c + y) + algebraMap A S W.a₁*(algebraMap A S b + x) +
    algebraMap A S W.a₃)

variable {W : WeierstrassCurve.Affine A} {b c : A} {x y : S} {u v : T}

theorem PDPair.transport (s : PDPair W b c I x y) (t : PDPair W b c J u v)
    (h : DividedPowers I) (k : DividedPowers J)
    {p a : ℕ} (hp : p.Prime) (ha : (p : T)^a = 0)
    (f : S →ₐ[A] T) (hf : h.IsDPMorphism k f.toRingHom) :
    f x = u ↔ f y = v := by
  have eq := congrArg f (((W.map (algebraMap A S)).equation_iff' _ _).mp s.eq)
  have ef : (W.map (algebraMap A T)).Equation (algebraMap A T b + f x)
      (algebraMap A T c + f y) := by
    rw [WeierstrassCurve.Affine.equation_iff']
    simpa only [WeierstrassCurve.Affine.map,WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₂,WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,
      WeierstrassCurve.map_a₆,map_sub,map_add,map_mul,map_pow,map_zero,f.commutes] using eq
  have dx : algebraMap A T b + f x - (algebraMap A T b + u) ∈ J := by
    rw [add_sub_add_left_eq_sub]
    exact J.sub_mem (hf.1 (Ideal.mem_map_of_mem f.toRingHom s.mx)) t.mx
  have dy : algebraMap A T c + f y - (algebraMap A T c + v) ∈ J := by
    rw [add_sub_add_left_eq_sub]
    exact J.sub_mem (hf.1 (Ideal.mem_map_of_mem f.toRingHom s.my)) t.my
  simpa only [add_right_inj] using pdEndpoint_unique _ k hp ha t.eq ef dx dy t.hx t.hy

theorem pdFreeSwitch (s : PDPair W b c I x y) (t : PDPair W b c J u v)
    (h : DividedPowers I) (k : DividedPowers J)
    {p a : ℕ} (hp : p.Prime) (ha : (p : A)^a = 0)
    (ss : pdFreeTo A h x h) (st : pdFreeTo A h x k)
    (tt : pdFreeTo A k v k) (ts : pdFreeTo A k v h) :
    ∃ e : S ≃ₐ[A] T, h.IsDPMorphism k e.toAlgHom.toRingHom ∧
      k.IsDPMorphism h e.symm.toAlgHom.toRingHom ∧ e x = u ∧ e y = v := by
  obtain ⟨f,⟨hf,fx⟩,_⟩ := st u t.mx
  obtain ⟨g,⟨hg,gy⟩,_⟩ := ts y s.my
  have ht : (p : T)^a = 0 := by simpa using congrArg (algebraMap A T) ha
  have hs : (p : S)^a = 0 := by simpa using congrArg (algebraMap A S) ha
  have fy := (s.transport t h k hp ht f hf).mp fx
  have gx := (t.transport s k h hp hs g hg).mpr gy
  have hi := pdFree_inverse h k s.mx ss f g hf hg (by rw [fx,gx])
  have hj := pdFree_inverse k h t.my tt g f hg hf (by rw [gy,fy])
  exact ⟨AlgEquiv.ofAlgHom f g (AlgHom.ext hj) (AlgHom.ext hi),hf,hg,fx,fy⟩

end Q484.Crystal
