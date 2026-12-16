import Q473Plus.Lie.Quadrics

namespace Q473Plus.Lie.Greenberg

variable {A B ι R : Type*}

def rawSum (zero : B) (add : B → B → B) (u : ι → B) : List ι → B
  | [] => zero
  | i :: l => add (u i) (rawSum zero add u l)

def rawOptionSum (zero : B) (add : B → B → B) (l : List ι) (u : Option ι → B) : B :=
  add (u none) (rawSum zero add (fun i => u (some i)) l)

def rawForm (zero : B) (add mul : B → B → B) (lift : A → B) (l : List ι)
    (a : Option ι → Option ι → A) (q : B) (y : ι → B) : B :=
  rawOptionSum zero add l fun i =>
    rawOptionSum zero add l fun j =>
      mul (mul (lift (a i j)) (i.elim q y)) (j.elim q y)

variable [CommRing R]

theorem rawSum_eval [Fintype ι] (zero : B) (add : B → B → B)
    (l : List ι) (hn : l.Nodup) (hall : ∀ i, i ∈ l)
    (e : B → R) (hz : e zero = 0) (ha : ∀ u v, e (add u v) = e u + e v)
    (u : ι → B) : e (rawSum zero add u l) = ∑ i, e (u i) := by
  classical
  have aux (m : List ι) (h : m.Nodup) :
      e (rawSum zero add u m) = ∑ i ∈ m.toFinset, e (u i) := by
    induction m with
    | nil => simp [rawSum, hz]
    | cons i m ih =>
      obtain ⟨hi,hm⟩ := List.nodup_cons.mp h
      rw [rawSum, ha, ih hm, List.toFinset_cons, Finset.sum_insert (by simpa using hi)]
  have hl : l.toFinset = Finset.univ := by ext i; simp [hall i]
  rw [aux l hn, hl]

theorem rawOptionSum_eval [Fintype ι] (zero : B) (add : B → B → B)
    (l : List ι) (hn : l.Nodup) (hall : ∀ i, i ∈ l)
    (e : B → R) (hz : e zero = 0) (ha : ∀ u v, e (add u v) = e u + e v)
    (u : Option ι → B) : e (rawOptionSum zero add l u) = ∑ i, e (u i) := by
  rw [rawOptionSum, ha, rawSum_eval zero add l hn hall e hz ha, Fintype.sum_option]

variable {S : Type*} [CommRing S]

theorem rawForm_eval [Fintype ι] (zero : B) (add mul : B → B → B) (lift : A → B)
    (l : List ι) (hn : l.Nodup) (hall : ∀ i, i ∈ l)
    (a : Option ι → Option ι → A) (q : B) (y : ι → B)
    (d : A → S) (f : S →+* R) (e : B → R)
    (hz : e zero = 0) (ha : ∀ u v, e (add u v) = e u + e v)
    (hm : ∀ u v, e (mul u v) = e u * e v) (hc : ∀ x, e (lift x) = f (d x)) :
    e (rawForm zero add mul lift l a q y) = form (fun i j => d (a i j)) f (e q) (e ∘ y) := by
  have he (i : Option ι) : e (i.elim q y) = i.elim (e q) (e ∘ y) := by cases i <;> rfl
  simp only [rawForm, rawOptionSum_eval zero add l hn hall e hz ha, hm, hc, he, form]

theorem rawForm_fin {n : ℕ} (zero : B) (add mul : B → B → B) (lift : A → B)
    (a : Option (Fin n) → Option (Fin n) → A) (q : B) (y : Fin n → B)
    (d : A → S) (f : S →+* R) (e : B → R)
    (hz : e zero = 0) (ha : ∀ u v, e (add u v) = e u + e v)
    (hm : ∀ u v, e (mul u v) = e u * e v) (hc : ∀ x, e (lift x) = f (d x)) :
    e (rawForm zero add mul lift (List.ofFn id) a q y) =
      form (fun i j => d (a i j)) f (e q) (e ∘ y) := by
  refine rawForm_eval zero add mul lift _ ?_ ?_ a q y d f e hz ha hm hc
  · exact List.nodup_ofFn_ofInjective Function.injective_id
  · intro i
    exact List.mem_ofFn.mpr ⟨i,rfl⟩

end Q473Plus.Lie.Greenberg
