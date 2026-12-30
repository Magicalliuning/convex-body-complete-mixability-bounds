import RimEntries

/-! Three finite tests whose only real input is the ordered vertex list.
Each test asks for infeasibility of at least one explicit array of linear constraints. -/
noncomputable section
open Set
namespace PentMix.Table.Rim

variable {P : Set E} {p : Fin 5 → E} {m : ℕ} {α : Type}

def pin (p : Fin 5 → E) (j k : Fin 5) : Prop :=
  det (p 0) (p 1) (p j) ≠ 0 ∧ det (p 0) (p 1) (p k) ≠ 0 ∧
    det (mean p) (Local.pivot (mean p) (p 0) (p 1) (p j))
      (Local.pivot (mean p) (p 0) (p 1) (p k)) ≠ 0

def array (p : Fin 5 → E) (rows : E → α → Fin m → E) (t : Fin 5 → α) :
    Fin 5 → Fin (m+1) → E :=
  fun j => Fin.cons (p j) (rows (target p j m) (t j))

def available (p : Fin 5 → E) (m : ℕ) (ok : E → α → Prop) (t : Fin 5 → α) :=
  ∀ j, ok (target p j m) (t j)

def FiniteTest (p : Fin 5 → E) (rows : E → α → Fin m → E) (ok : E → α → Prop) :=
  ∃ j k, pin p j k ∧ ∃ t : Fin 5 → α, available p m ok t ∧
    ∀ G, ¬ Bad (array p rows t) (fun _ => 0) j k G

lemma pin_iff (hp : IsPentagon P) (h : ordered P p) (j k : Fin 5) :
    pin p j k ↔ legal P p j k := by
  rw [pin,mean_eq hp h]
  rfl

lemma available_array (hp : IsPentagon P) (h : ordered P p) (hm : 2 ≤ m)
    {ok : E → α → Prop} (hex : ∀ q ∈ P, ∃ t : α, ok q t) :
    ∃ t, available p m ok t := by
  choose c hc using fun i => hex _ (target_ok hp h i hm).1
  exact ⟨c,hc⟩

lemma inscribe (hp : IsPentagon P) (h : ordered P p) (hm : 2 ≤ m)
    {rows : E → α → Fin m → E} {ok : E → α → Prop}
    (good : ∀ x ∈ P, ∀ t, ok x t → Good P x (rows x t))
    {t : Fin 5 → α} (ht : available p m ok t) :
    Inscribed P p (m+1) (array p rows t) := by
  have hb (i : Fin 5) : Good P (target p i m) (rows (target p i m) (t i)) :=
    good _ (target_ok hp h i hm).1 _ (ht i)
  have hf (i : Fin 5) : (∀ j, array p rows t i j ∈ frontier P) ∧
      ∑ j, array p rows t i j = (m+1) • centroid P := by
    have H := prepend (hb i).1 (vertex_boundary hp h i) (hb i).2
    exact ⟨H.1,H.2.trans (target_ok hp h i hm).2⟩
  exact ⟨fun _ => ⟨0,rfl⟩,fun i j => .inr ((hf i).1 j),
    fun i => ⟨fun j => hp.1.isClosed.frontier_subset ((hf i).1 j),(hf i).2⟩⟩

lemma sufficient (hp : IsPentagon P) (h : ordered P p) (hm : 2 ≤ m)
    {rows : E → α → Fin m → E} {ok : E → α → Prop}
    (good : ∀ x ∈ P, ∀ t, ok x t → Good P x (rows x t))
    (ht : FiniteTest p rows ok) : Published P (m+1) := by
  obtain ⟨j,k,h₁,t,h₂,h₃⟩ := ht
  exact Test.published hp h
    ⟨j,k,(pin_iff hp h _ _).mp h₁,_,inscribe hp h hm good h₂,fun _ => 0,fun _ => rfl,h₃⟩

def Three (p : Fin 5 → E) := FiniteTest p (row2 p) (usable2 p)
def Four (p : Fin 5 → E) := FiniteTest p (row3 p) (usable3 p)
def Five (p : Fin 5 → E) := FiniteTest p (row4 p) (usable4 p)

theorem lengths :
    Fintype.card Code3 = 10 ∧ Fintype.card Code4 = 200 ∧ Fintype.card Code5 = 4000 := by
  simp [Code3,Code4,Code5,Step]

theorem nonempty (hp : IsPentagon P) (h : ordered P p) :
    (∃ j k, pin p j k) ∧
    (∃ t, available p 2 (usable2 p) t) ∧
    (∃ t, available p 3 (usable3 p) t) ∧
    (∃ t, available p 4 (usable4 p) t) := by
  obtain ⟨j,k,h₁⟩ := pivots h
  exact ⟨⟨j,k,(pin_iff hp h _ _).mpr h₁⟩,
    available_array hp h le_rfl (fun _ => exists2 hp h),
    available_array hp h (by decide : 2 ≤ (3:ℕ)) (fun _ => exists3 hp h),
    available_array hp h (by decide : 2 ≤ (4:ℕ)) (fun _ => exists4 hp h)⟩

theorem three (hp : IsPentagon P) (h : ordered P p) (ht : Three p) : Published P 3 :=
  sufficient hp h (m:=2) (rows:=row2 p) (ok:=usable2 p) le_rfl
    (fun _ _ _ => good2 hp h) ht

theorem four (hp : IsPentagon P) (h : ordered P p) (ht : Four p) : Published P 4 :=
  sufficient hp h (m:=3) (rows:=row3 p) (ok:=usable3 p) (by decide)
    (fun _ hx _ => good3 hp h hx) ht

theorem five (hp : IsPentagon P) (h : ordered P p) (ht : Five p) : Published P 5 :=
  sufficient hp h (m:=4) (rows:=row4 p) (ok:=usable4 p) (by decide)
    (fun _ hx _ => good4 hp h hx) ht

theorem all_counts (hp : IsPentagon P) (h : ordered P p) (h₃ : Three p)
    (h₄ : Four p) (h₅ : Five p) : ∀ n : ℕ, 3 ≤ n → Published P n := by
  simp_rw [published_iff hp,mix_all_iff]
  exact ⟨(published_iff hp _).mp (three hp h h₃), (published_iff hp _).mp (four hp h h₄),
    (published_iff hp _).mp (five hp h h₅)⟩

/-- Failure is equivalent to failure of the same count inside the residual set
where its corresponding test fails. The failed test alone has no asserted converse. -/
theorem same_body (hp : IsPentagon P) (h : ordered P p) :
    (∃ n : ℕ, 3 ≤ n ∧ ¬ Published P n) ↔
    (¬ Three p ∧ ¬ Published P 3) ∨ (¬ Four p ∧ ¬ Published P 4) ∨
    (¬ Five p ∧ ¬ Published P 5) := by
  constructor
  · intro hf
    obtain ⟨n,hn,hn',hbad⟩ := (bad_count P hp).mp hf
    have hfail : ¬ Published P n := fun hs => hbad ((published_iff hp n).mp hs)
    rcases (show n=3 ∨ n=4 ∨ n=5 by omega) with rfl|rfl|rfl
    · exact .inl ⟨fun ht => hfail (three hp h ht),hfail⟩
    · exact .inr (.inl ⟨fun ht => hfail (four hp h ht),hfail⟩)
    · exact .inr (.inr ⟨fun ht => hfail (five hp h ht),hfail⟩)
  · rintro (⟨_,hf⟩|⟨_,hf⟩|⟨_,hf⟩)
    · exact ⟨3,le_rfl,hf⟩
    · exact ⟨4,by decide,hf⟩
    · exact ⟨5,by decide,hf⟩

theorem solve_of_arrays
    (hc : ∀ p : Fin 5 → E, CCW (p 0) (p 1) (p 2) (p 3) (p 4) → Three p ∧ Four p ∧ Five p) :
    AllPentagons := by
  intro K n hb he hn
  have hp : IsPentagon K := ⟨hb.1,hb.2.1,hb.2.2,he⟩
  obtain ⟨a,b,c,d,e,h⟩ := exists_cycle hp
  let p : Fin 5 → E := ![a,b,c,d,e]
  obtain ⟨h₃,h₄,h₅⟩ := hc p
    ⟨h.abc,h.abd,h.abe,h.acd,h.ace,h.ade,h.bcd,h.bce,h.bde,h.cde⟩
  exact all_counts hp (p:=p) h h₃ h₄ h₅ n hn

end PentMix.Table.Rim
