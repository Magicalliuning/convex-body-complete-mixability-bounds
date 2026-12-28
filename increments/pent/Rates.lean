import Potentials
import SymRows

/- Each of the 22 scalar inequalities has a five-row certificate.
Columns may have repeated points and none of the rows need be invertible. -/
noncomputable section
namespace PentMix.Table.Five
variable {P : Set E} {s a b c d e : E} {f : C(E,ℝ)}

def Rates (f : C(E,ℝ)) (a b c d e : E) (u v w x y : ℝ) : Prop :=
  u+v+w+x+y=0 ∧
  u+v+w ≤ row f a b c ∧
  u+v+x ≤ row f a b d ∧
  u+v+y ≤ row f a b e ∧
  u+w+x ≤ row f a c d ∧
  u+w+y ≤ row f a c e ∧
  u+x+y ≤ row f a d e ∧
  v+w+x ≤ row f b c d ∧
  v+w+y ≤ row f b c e ∧
  v+x+y ≤ row f b d e ∧
  w+x+y ≤ row f c d e

set_option maxHeartbeats 1200000 in
theorem get_rates (hp : IsPentagon P) (hf : ∀ x ∈ Dual.slice 5 P s, 0 ≤ ∑ i, f (x i))
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hd : d ∈ P) (he : e ∈ P)
    (ht : a+b+c+d+e=s) : ∃ u v w x y, Rates f a b c d e u v w x y := by
  apply potentials
  have hbea : row f b e a = row f a b e := by unfold row; ring
  have hdac : row f d a c = row f a c d := by unfold row; ring
  have hcdb : row f c d b = row f b c d := by unfold row; ring
  have hecd : row f e c d = row f c d e := by unfold row; ring
  have hcea : row f c e a = row f a c e := by unfold row; ring
  have heac : row f e a c = row f a c e := by unfold row; ring
  have hdcb : row f d c b = row f b c d := by unfold row; ring
  have hcda : row f c d a = row f a c d := by unfold row; ring
  have hdae : row f d a e = row f a d e := by unfold row; ring
  have hecb : row f e c b = row f b c e := by unfold row; ring
  have hbec : row f b e c = row f b c e := by unfold row; ring
  have hbca : row f b c a = row f a b c := by unfold row; ring
  have head : row f e a d = row f a d e := by unfold row; ring
  have hdeb : row f d e b = row f b d e := by unfold row; ring
  have hbda : row f b d a = row f a b d := by unfold row; ring
  have hceb : row f c e b = row f b c e := by unfold row; ring
  have hdce : row f d c e = row f c d e := by unfold row; ring
  have hbdc : row f b d c = row f b c d := by unfold row; ring
  have hdca : row f d c a = row f a c d := by unfold row; ring
  have hcae : row f c a e = row f a c e := by unfold row; ring
  have hedb : row f e d b = row f b d e := by unfold row; ring
  have hbed : row f b e d = row f b d e := by unfold row; ring
  have hdea : row f d e a = row f a d e := by unfold row; ring
  have hcad : row f c a d = row f a c d := by unfold row; ring
  have heab : row f e a b = row f a b e := by unfold row; ring
  have hced : row f c e d = row f c d e := by unfold row; ring
  have kabdce := col5 (s:=s) ha hb hd hc he (by rw [← ht]; abel)
  have kbeadc := col5 (s:=s) hb he ha hd hc (by rw [← ht]; abel)
  have keacbd := col5 (s:=s) he ha hc hb hd (by rw [← ht]; abel)
  have kacedb := col5 (s:=s) ha hc he hd hb (by rw [← ht]; abel)
  have kbeacd := col5 (s:=s) hb he ha hc hd (by rw [← ht]; abel)
  have kdacbe := col5 (s:=s) hd ha hc hb he (by rw [← ht]; abel)
  have kacdeb := col5 (s:=s) ha hc hd he hb (by rw [← ht]; abel)
  have kbdace := col5 (s:=s) hb hd ha hc he (by rw [← ht]; abel)
  have kdaebc := col5 (s:=s) hd ha he hb hc (by rw [← ht]; abel)
  have kabedc := col5 (s:=s) ha hb he hd hc (by rw [← ht]; abel)
  have kbcaed := col5 (s:=s) hb hc ha he hd (by rw [← ht]; abel)
  have kcadbe := col5 (s:=s) hc ha hd hb he (by rw [← ht]; abel)
  have kacebd := col5 (s:=s) ha hc he hb hd (by rw [← ht]; abel)
  have kdaceb := col5 (s:=s) hd ha hc he hb (by rw [← ht]; abel)
  have kabecd := col5 (s:=s) ha hb he hc hd (by rw [← ht]; abel)
  have kbdaec := col5 (s:=s) hb hd ha he hc (by rw [← ht]; abel)
  have kacdbe := col5 (s:=s) ha hc hd hb he (by rw [← ht]; abel)
  have kdaecb := col5 (s:=s) hd ha he hc hb (by rw [← ht]; abel)
  have kadceb := col5 (s:=s) ha hd hc he hb (by rw [← ht]; abel)
  have kbcade := col5 (s:=s) hb hc ha hd he (by rw [← ht]; abel)
  have kcaebd := col5 (s:=s) hc ha he hb hd (by rw [← ht]; abel)
  have kabcde := col5 (s:=s) ha hb hc hd he ht
  have kcadeb := col5 (s:=s) hc ha hd he hb (by rw [← ht]; abel)
  have kadecb := col5 (s:=s) ha hd he hc hb (by rw [← ht]; abel)
  have kabdec := col5 (s:=s) ha hb hd he hc (by rw [← ht]; abel)
  have keadbc := col5 (s:=s) he ha hd hb hc (by rw [← ht]; abel)
  have kabced := col5 (s:=s) ha hb hc he hd (by rw [← ht]; abel)
  have kcabed := col5 (s:=s) hc ha hb he hd (by rw [← ht]; abel)
  have keacdb := col5 (s:=s) he ha hc hd hb (by rw [← ht]; abel)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := row_sum hp hf kabdce kbeadc keacbd
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b e + row f b e a + row f d a c + row f c d b + row f e c d at h
    linarith only [h,hbea,hdac,hcdb,hecd]
  · have h := row_sum hp hf kacedb kbeacd kdacbe
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b d + row f c e a + row f e a c + row f d c b + row f b d e at h
    linarith only [h,hcea,heac,hdcb]
  · have h := row_sum hp hf kacdeb kbdace kdaebc
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b d + row f c d a + row f d a e + row f e c b + row f b e c at h
    linarith only [h,hcda,hdae,hecb,hbec]
  · have h := row_sum hp hf kabedc kbcaed kcadbe
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b c + row f b c a + row f e a d + row f d e b + row f c d e at h
    linarith only [h,hbca,head,hdeb]
  · have h := row_sum hp hf kacebd kbdace kdaceb
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b d + row f c d a + row f e a c + row f b c e + row f d e b at h
    linarith only [h,hcda,heac,hdeb]
  · have h := row_sum hp hf kabecd kbdaec kdacbe
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b d + row f b d a + row f e a c + row f c e b + row f d c e at h
    linarith only [h,hbda,heac,hceb,hdce]
  · have h := row_sum hp hf kacdbe kbeadc kdaecb
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b d + row f c e a + row f d a e + row f b d c + row f e c b at h
    linarith only [h,hcea,hdae,hbdc,hecb]
  · have h := row_sum hp hf kadceb kbcade kcaebd
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b c + row f d c a + row f c a e + row f e d b + row f b e d at h
    linarith only [h,hdca,hcae,hedb,hbed]
  · have h := row_sum hp hf kabcde kbdaec kcaebd
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b c + row f b d a + row f c a e + row f d e b + row f e c d at h
    linarith only [h,hbda,hcae,hdeb,hecd]
  · have h := row_sum hp hf kacedb kbeacd kcadbe
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b c + row f c e a + row f e a d + row f d c b + row f b d e at h
    linarith only [h,hcea,head,hdcb]
  · have h := row_sum hp hf kacebd kbdace kcadeb
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b c + row f c d a + row f e a d + row f b c e + row f d e b at h
    linarith only [h,hcda,head,hdeb]
  · have h := row_sum hp hf kabecd kbdaec kcadbe
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b c + row f b d a + row f e a d + row f c e b + row f d c e at h
    linarith only [h,hbda,head,hceb,hdce]
  · have h := row_sum hp hf kadecb kbeadc kcadbe
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b c + row f d e a + row f e a d + row f c d b + row f b c e at h
    linarith only [h,hdea,head,hcdb]
  · have h := row_sum hp hf kacdeb kbdace keacbd
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b e + row f c d a + row f d a c + row f e c b + row f b e d at h
    linarith only [h,hcda,hdac,hecb,hbed]
  · have h := row_sum hp hf kabdec kbeacd kdacbe
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b d + row f b e a + row f d a c + row f e c b + row f c d e at h
    linarith only [h,hbea,hdac,hecb]
  · have h := row_sum hp hf kacedb kbdace keadbc
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b e + row f c d a + row f e a d + row f d c b + row f b e c at h
    linarith only [h,hcda,head,hdcb,hbec]
  · have h := row_sum hp hf kabced kbeadc kcadbe
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b c + row f b e a + row f c a d + row f e d b + row f d c e at h
    linarith only [h,hbea,hcad,hedb,hdce]
  · have h := row_sum hp hf kabedc kbdace kcabed
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b c + row f b d a + row f e a b + row f d c e + row f c e d at h
    linarith only [h,hbda,heab,hdce,hced]
  · have h := row_sum hp hf kabecd kbeadc kcadbe
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b c + row f b e a + row f e a d + row f c d b + row f d c e at h
    linarith only [h,hbea,head,hcdb,hdce]
  · have h := row_sum hp hf kacebd kbdace keacdb
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b e + row f c d a + row f e a c + row f b c d + row f d e b at h
    linarith only [h,hcda,heac,hdeb]
  · have h := row_sum hp hf kabecd kbeadc kdacbe
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b d + row f b e a + row f e a c + row f c d b + row f d c e at h
    linarith only [h,hbea,heac,hcdb,hdce]
  · have h := row_sum hp hf kacedb kbeacd keadbc
    rw [Fin.sum_univ_five] at h
    change 0 ≤ row f a b e + row f c e a + row f e a d + row f d c b + row f b d c at h
    linarith only [h,hcea,head,hdcb,hbdc]

end PentMix.Table.Five

