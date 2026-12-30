import BucketRound

/-! Minima at equal lattice sums convert each test on up to five labels to
a bounded list of tests involving at most two independent indices. -/
noncomputable section
open Set
namespace PentMix.Table.Mesh

variable {ι : Type} {n : ℕ} {A : ι → Bin} {w : ι → ℤ} {B : ℤ} {near : Bin → Prop}

def sums (A : ι → Bin) : Set Bin := range (fun r : ι × ι => A r.1 + A r.2)

def level (A : ι → Bin) (s : sums A) : Bin := s.val

def index (A : ι → Bin) (i j : ι) : sums A :=
  ⟨A i + A j,(i,j),rfl⟩

lemma finite_sums [Finite ι] (A : ι → Bin) : (sums A).Finite :=
  finite_range _

def Under (A : ι → Bin) (w : ι → ℤ) (p : sums A → ℤ) :=
  ∀ i j, p (index A i j) ≤ w i + w j

def Tight (A : ι → Bin) (w : ι → ℤ) (p : sums A → ℤ) :=
  ∀ u, ∃ i j, A i + A j = level A u ∧ p u = w i + w j

theorem minimize [Finite ι] (A : ι → Bin) (w : ι → ℤ) :
    ∃ p, Under A w p ∧ Tight A w p := by
  classical
  let _ := Fintype.ofFinite ι
  have hm (u : sums A) : ∃ i j, A i+A j = level A u ∧
      ∀ i' j', A i'+A j' = level A u → w i+w j ≤ w i'+w j' := by
    let candidates := Finset.univ.filter (fun ij : ι × ι => A ij.1 + A ij.2 = level A u)
    have hn : candidates.Nonempty := by
      obtain ⟨ij,h⟩ := u.property
      exact ⟨ij,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
    obtain ⟨s,hs,hl⟩ := candidates.exists_min_image (fun ij => w ij.1+w ij.2) hn
    exact ⟨s.1,s.2,(Finset.mem_filter.mp hs).2,fun i j h =>
      hl (i,j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩
  choose a b he hl using hm
  exact ⟨fun u => w (a u) + w (b u),fun i j => hl (index A i j) i j rfl,
    fun u => ⟨a u,b u,he u,rfl⟩⟩

lemma Tight.bound {p : sums A → ℤ} (h : Tight A w p) (hb : ∀ i, |w i| ≤ B) :
    ∀ u, |p u| ≤ 2*B := by
  intro u
  obtain ⟨i,j,_,he⟩ := h u
  rw [he,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (hb i) (hb j))

def Final (A : ι → Bin) (w : ι → ℤ) (n : ℕ) (near : Bin → Prop)
    (p : sums A → ℤ) (q : sums (level A) → ℤ) : Prop :=
  (n=3 ∧ ∀ u i, near (level A u + A i) → 0 ≤ p u + w i) ∨
  (n=4 ∧ ∀ u v, near (level A u + level A v) → 0 ≤ p u + p v) ∨
  (n=5 ∧ ∀ u i, near (level (level A) u + A i) → 0 ≤ q u + w i)

def Tables (A : ι → Bin) (w : ι → ℤ) (B : ℤ) (n : ℕ) (near : Bin → Prop) : Prop :=
  ∃ (p : sums A → ℤ) (q : sums (level A) → ℤ),
    (∀ u, |p u| ≤ 2*B) ∧ (∀ u, |q u| ≤ 4*B) ∧ Under A w p ∧ Under (level A) p q ∧
    Final A w n near p q

def Full (A : ι → Bin) (w : ι → ℤ) (n : ℕ) (near : Bin → Prop) :=
  ∀ j : Fin n → ι, near (∑ i, A (j i)) → 0 ≤ ∑ i, w (j i)

lemma full3_iff :
    Full A w 3 near ↔ ∀ i j k, near (A i+A j+A k) → 0 ≤ w i+w j+w k := by
  unfold Full
  simp only [Fin.sum_univ_three]
  exact ⟨fun h i j k => h ![i,j,k],fun h x => h (x 0) (x 1) (x 2)⟩

lemma full4_iff :
    Full A w 4 near ↔ ∀ i j k l, near ((A i+A j)+(A k+A l)) →
      0 ≤ (w i+w j)+(w k+w l) := by
  unfold Full
  simp only [Fin.sum_univ_four,add_assoc]
  exact ⟨fun h i j k l => h ![i,j,k,l],fun h x => h (x 0) (x 1) (x 2) (x 3)⟩

lemma full5_iff :
    Full A w 5 near ↔ ∀ i j k l r, near ((A i+A j)+(A k+A l)+A r) →
      0 ≤ (w i+w j)+(w k+w l)+w r := by
  unfold Full
  simp only [Fin.sum_univ_five,add_assoc]
  exact ⟨fun h i j k l r => h ![i,j,k,l,r],fun h x => h (x 0) (x 1) (x 2) (x 3) (x 4)⟩

theorem Tables.full (h : Tables A w B n near) : Full A w n near := by
  obtain ⟨p,q,_,_,hp,hq,hf⟩ := h
  rcases hf with ⟨rfl,hr⟩|⟨rfl,hr⟩|⟨rfl,hr⟩
  · apply full3_iff.mpr
    exact fun i j k hk => (hr (index A i j) k hk).trans (add_le_add (hp i j) le_rfl)
  · apply full4_iff.mpr
    exact fun i j k l hl => (hr (index A i j) (index A k l) hl).trans
      (add_le_add (hp i j) (hp k l))
  · apply full5_iff.mpr
    intro i j k l r he
    exact (hr (index (level A) (index A i j) (index A k l)) r he).trans
      (add_le_add ((hq _ _).trans (add_le_add (hp i j) (hp k l))) le_rfl)

theorem Full.tables [Finite ι] (hn : 3 ≤ n) (hn' : n ≤ 5) (hb : ∀ i, |w i| ≤ B)
    (h : Full A w n near) : Tables A w B n near := by
  obtain ⟨p,hp,hpt⟩ := minimize A w
  have _ : Finite (sums A) := (finite_sums A).to_subtype
  obtain ⟨q,hq,hqt⟩ := minimize (level A) p
  have pb := hpt.bound hb
  have qb (u) : |q u| ≤ 4*B := (hqt.bound pb u).trans (le_of_eq (by ring))
  refine ⟨p,q,pb,qb,hp,hq,?_⟩
  rcases (show n=3 ∨ n=4 ∨ n=5 by omega) with rfl|rfl|rfl
  · refine Or.inl ⟨rfl,?_⟩
    intro u k hk
    obtain ⟨i,j,he,hw⟩ := hpt u
    rw [hw]
    rw [← he] at hk
    exact full3_iff.mp h i j k hk
  · refine Or.inr (Or.inl ⟨rfl,?_⟩)
    intro u v huv
    obtain ⟨i,j,he,hw⟩ := hpt u
    obtain ⟨k,l,he',hw'⟩ := hpt v
    rw [hw,hw']
    rw [← he,← he'] at huv
    exact full4_iff.mp h i j k l huv
  · refine Or.inr (Or.inr ⟨rfl,?_⟩)
    intro u r hur
    obtain ⟨a,b,ha,hb'⟩ := hqt u
    obtain ⟨i,j,he,hw⟩ := hpt a
    obtain ⟨k,l,he',hw'⟩ := hpt b
    rw [hb',hw,hw']
    rw [← ha,← he,← he'] at hur
    exact full5_iff.mp h i j k l r hur

end PentMix.Table.Mesh
