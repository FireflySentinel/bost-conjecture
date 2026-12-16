import Bost.An.Conn.Existence

namespace Bost.An

theorem connExists {H : Type} [Group H] (L : WordLen H) : ConnExists L :=
  Cn.connExists_of_channel (exists_channel L)

end Bost.An
