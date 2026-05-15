#ifndef _score_hpp_INCLUDED
#define _score_hpp_INCLUDED
#define PART_UNDEF 0

namespace CaDiCaL {

class Partition {
  unsigned m_min : 16, m_max : 16;

public:
  Partition () :  m_min (PART_UNDEF), m_max (PART_UNDEF) {}
  Partition (const unsigned c) : m_min (c), m_max (c) {}
  Partition (const unsigned min, const unsigned max) : m_min (min), m_max (max) {}
  Partition (const Partition &p) : m_min (p.m_min), m_max (p.m_max) {}
  bool undef () const { return m_min == PART_UNDEF; }
  void reset () { m_min = m_max = PART_UNDEF; }
  bool singleton () const { return m_min == m_max; }
  void join (const unsigned np) {
    if (np == PART_UNDEF)
      return;
    if (undef ())
      m_min = m_max = np;
    else if (np > m_max)
      m_max = np;
    else if (np < m_min)
      m_min = np;
  }
  void join (const Partition &o) {
    if (o.undef ())
      return;
    join (o.min ());
    join (o.max ());
  }
  unsigned min () const { return m_min; }
  unsigned max () const { return m_max; }
  bool operator== (const Partition &r) { return m_min == r.min () && m_max == r.max (); }
  bool operator!= (const Partition &r) { return m_min != r.min () || m_max != r.max (); }
  Partition& operator= (const Partition &r) { m_min = r.m_min; m_max = r.m_max; return *this; }
};

struct score_smaller {
  Internal *internal;
  score_smaller (Internal *i) : internal (i) {}
  bool operator() (unsigned a, unsigned b);
};

typedef heap<score_smaller> ScoreSchedule;

} // namespace CaDiCaL

#endif
